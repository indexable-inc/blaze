# Installs blaze on Windows 10 (1803) or newer, x86-64:
#
#   irm https://blaze-releases.ix.dev/install.ps1 | iex
#
#   $env:BLAZE_VERSION = '0.20261224.0'   this release and not the latest
#   $env:BLAZE_MINIMAL = '1'              only the programs: PATH stays as it is
#   For offline use set BLAZE_VERSION, BLAZE_ARCHIVE (local .tar.gz) and
#   BLAZE_SHA256SUMS (local manifest from a trusted source) before running this file.
#
# It asks nothing and replaces an older blaze. Nothing is installed until the archive matches the release's checksum.
# Everything goes in .blaze in your user folder; to uninstall, delete that folder and its line in your PATH.
#
# BLAZE_HOME names another folder. BLAZE_RELEASES names another https:// place laid out like blaze's.
# It never calls `exit`, which would close the window of who pasted the line above.

# In a function, so that a script cut short by the network runs nothing, and no setting stays behind.
function Install-Blaze {
    Set-StrictMode -Version 2
    $ErrorActionPreference = 'Stop'
    # Its bar makes Windows PowerShell 5 download many times slower.
    $ProgressPreference = 'SilentlyContinue'
    [Net.ServicePointManager]::SecurityProtocol = [Net.ServicePointManager]::SecurityProtocol -bor [Net.SecurityProtocolType]::Tls12

    $releases = if ($env:BLAZE_RELEASES) { $env:BLAZE_RELEASES.TrimEnd('/') } else { 'https://blaze-releases.ix.dev' }
    # The second is for blaze's own test.
    if ($releases -notmatch '^(https://|http://127\.0\.0\.1:)') { throw 'BLAZE_RELEASES must start with https://' }
    $machine = [Runtime.InteropServices.RuntimeInformation]::OSArchitecture
    if ($machine -ne 'X64') { throw "blaze has no build for Windows on $machine, only for x86-64." }
    $tar = Join-Path $env:SystemRoot 'System32\tar.exe'
    if (-not (Test-Path $tar)) { throw 'installing blaze needs the tar.exe that Windows has since version 1803.' }

    function Get-Text($url) {
        $body = (Invoke-WebRequest -UseBasicParsing -Uri $url).Content
        if ($body -is [byte[]]) { $body = [Text.Encoding]::UTF8.GetString($body) }
        return $body.Trim()
    }

    $version = $env:BLAZE_VERSION
    $offline = $env:BLAZE_ARCHIVE -or $env:BLAZE_SHA256SUMS
    if ($offline -and (-not $version -or -not $env:BLAZE_ARCHIVE -or -not $env:BLAZE_SHA256SUMS)) {
        throw 'Offline installation needs BLAZE_VERSION, BLAZE_ARCHIVE and BLAZE_SHA256SUMS.'
    }
    if (-not $version) {
        try { $version = Get-Text "$releases/channels/stable" } catch { throw "could not reach ${releases}: $_" }
    }
    $version = $version -replace '^v', ''
    if ($version -notmatch '\A[0-9]+(\.[0-9]+)*\z') { throw "not a blaze version: $version" }

    $folder = "blaze-v$version-x86_64-pc-windows-msvc"
    if ($offline) {
        $sums = Get-Content -LiteralPath $env:BLAZE_SHA256SUMS -Raw
    } else {
        try { $sums = Get-Text "$releases/v$version/SHA256SUMS" } catch { throw "there is no blaze release $version, or the network failed: $_" }
    }
    $want = $null
    foreach ($line in ($sums -split '\r?\n')) {
        if (-not $line) { continue }
        if ($line -cnotmatch '^([a-fA-F0-9]{64})  ([A-Za-z0-9_.-]+)$') { throw 'Invalid checksum row in SHA256SUMS.' }
        if ($Matches[2] -cne "$folder.tar.gz") { continue }
        if ($want) { throw "Duplicate checksum for $folder.tar.gz." }
        $want = $Matches[1]
    }
    if (-not $want) { throw "No Windows checksum for $folder.tar.gz in SHA256SUMS." }

    $root = if ($env:BLAZE_HOME) { $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($env:BLAZE_HOME) } else { Join-Path $env:USERPROFILE '.blaze' }
    $bin = Join-Path $root 'bin'
    New-Item -ItemType Directory -Force $bin | Out-Null
    # Beside its destination, so installing is a rename and not a copy.
    $temp = Join-Path $root ('.install.' + [Guid]::NewGuid().ToString('N'))
    New-Item -ItemType Directory $temp | Out-Null
    try {
        $archive = Join-Path $temp 'archive.tar.gz'
        if ($offline) {
            Copy-Item -LiteralPath $env:BLAZE_ARCHIVE -Destination $archive
        } else {
            Write-Host "Downloading blaze $version for Windows"
            for ($try = 1; ; $try++) {
                try { Invoke-WebRequest -UseBasicParsing -Uri "$releases/v$version/$folder.tar.gz" -OutFile $archive; break }
                catch { if ($try -eq 4) { throw "the download failed. Run this again to retry. $_" }; Start-Sleep $try }
            }
        }
        $got = (Get-FileHash -Algorithm SHA256 -LiteralPath $archive).Hash.ToLowerInvariant()
        if ($got -ne $want) { throw "the download does not match the release's checksum, so nothing was installed. It is $got, and SHA256SUMS says $want." }

        # The release writer emits one directory, then sorted regular files. Never extract links or extra paths.
        $files = @('LICENSE-APACHE', 'LICENSE-MIT', 'README.md', 'blaze-user.pdb', 'blaze.exe')
        $listing = @(& $tar -tzf $archive)
        if ($LASTEXITCODE -ne 0 -or $listing.Count -ne $files.Count + 1 -or $listing[0] -cnotin @($folder, "$folder/")) {
            throw "Unexpected archive layout for $folder."
        }
        for ($i = 0; $i -lt $files.Count; $i++) {
            if ($listing[$i + 1] -cne "$folder/$($files[$i])") { throw "Unexpected archive entry for $folder." }
        }
        $kinds = @(& $tar -tvzf $archive | ForEach-Object { $_[0] })
        if ($LASTEXITCODE -ne 0 -or ($kinds -join '') -cne ('d' + '-' * $files.Count)) { throw "Unexpected archive types for $folder." }
        & $tar -xzf $archive -C $temp
        if ($LASTEXITCODE -ne 0) { throw "could not unpack $folder.tar.gz" }
        $from = Join-Path $temp $folder
        $says = & (Join-Path $from 'blaze.exe') --version
        if ($LASTEXITCODE -ne 0 -or @($says).Count -ne 1 -or $says -cne "blaze $version") { throw "Expected blaze $version in $folder.tar.gz." }

        # Serialize writers. Windows allows renaming a running program. Replace it last.
        $lock = [IO.FileStream]::new((Join-Path $root '.install.lock'), 'OpenOrCreate', 'Write', 'None', 1, [IO.FileOptions]::DeleteOnClose)
        try {
            $saved = @{}
            $added = @()
            try {
                foreach ($file in $files) {
                    $to = Join-Path $bin $file
                    if ([IO.File]::Exists($to)) {
                        $backup = "$to.$([Guid]::NewGuid().ToString('N')).replaced"
                        [IO.File]::Move($to, $backup)
                        $saved[$to] = $backup
                    }
                    [IO.File]::Move((Join-Path $from $file), $to)
                    $added += $to
                }
            } catch {
                foreach ($path in $added) { [IO.File]::Delete($path) }
                foreach ($path in $saved.Keys) { [IO.File]::Move($saved[$path], $path) }
                throw
            }
            foreach ($backup in $saved.Values) {
                # A running executable may keep its backup open until it exits.
                Remove-Item -LiteralPath $backup -Force -ErrorAction SilentlyContinue
            }
        } finally { $lock.Dispose() }
    } finally {
        Remove-Item -Recurse -Force $temp -ErrorAction SilentlyContinue
    }
    Write-Host "Installed $says in $bin"

    if (-not $env:BLAZE_MINIMAL) {
        $key = [Microsoft.Win32.Registry]::CurrentUser.OpenSubKey('Environment', $true)
        try {
            # As it is written there: with its %NAMES%, which the usual way to read it would replace.
            $path = [string]$key.GetValue('Path', '', 'DoNotExpandEnvironmentNames')
            if (($path -split ';') -notcontains $bin) {
                $key.SetValue('Path', (@($bin) + @($path -split ';' | Where-Object { $_ }) -join ';'), 'ExpandString')
                # Tells programs that run, so that a new terminal has it.
                [Environment]::SetEnvironmentVariable('BLAZE_INSTALLED', $null, 'User')
                Write-Host 'Added blaze to your PATH'
            }
        } finally { $key.Close() }
        if (($env:Path -split ';') -notcontains $bin) { $env:Path = "$bin;$env:Path" }
    }
    Write-Host 'In a Rust project: blaze run'
}
Install-Blaze
