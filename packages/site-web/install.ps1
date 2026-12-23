# Installs blaze on Windows 10 (1803) or newer, x86-64:
#
#   irm https://blaze-releases.ix.dev/install.ps1 | iex
#
#   $env:BLAZE_VERSION = '0.20261224.0'   this release and not the latest
#   $env:BLAZE_MINIMAL = '1'              only the programs: PATH stays as it is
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
    if (-not $version) {
        try { $version = Get-Text "$releases/channels/stable" } catch { throw "could not reach ${releases}: $_" }
    }
    $version = $version -replace '^v', ''
    if ($version -notmatch '^\d+(\.\d+)*$') { throw "not a blaze version: $version" }

    $folder = "blaze-v$version-x86_64-pc-windows-msvc"
    try { $sums = Get-Text "$releases/v$version/SHA256SUMS" } catch { throw "there is no blaze release $version, or the network failed: $_" }
    $want = $sums -split "`n" | ForEach-Object { $hash, $name = -split $_; if ($name -eq "$folder.tar.gz") { $hash } }
    if (-not $want) { throw "blaze $version has no build for Windows. Others: https://github.com/indexable-inc/blaze/releases" }

    $root = if ($env:BLAZE_HOME) { $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($env:BLAZE_HOME) } else { Join-Path $env:USERPROFILE '.blaze' }
    $bin = Join-Path $root 'bin'
    New-Item -ItemType Directory -Force $bin | Out-Null
    # Beside its destination, so installing is a rename and not a copy.
    $temp = Join-Path $root ('.install.' + [Guid]::NewGuid().ToString('N'))
    New-Item -ItemType Directory $temp | Out-Null
    try {
        Write-Host "Downloading blaze $version for Windows"
        $archive = Join-Path $temp 'archive.tar.gz'
        for ($try = 1; ; $try++) {
            try { Invoke-WebRequest -UseBasicParsing -Uri "$releases/v$version/$folder.tar.gz" -OutFile $archive; break }
            catch { if ($try -eq 4) { throw "the download failed. Run this again to retry. $_" }; Start-Sleep $try }
        }
        $got = (Get-FileHash -Algorithm SHA256 $archive).Hash.ToLowerInvariant()
        if ($got -ne $want) { throw "the download does not match the release's checksum, so nothing was installed. It is $got, and SHA256SUMS says $want." }
        & $tar -xzf $archive -C $temp
        if ($LASTEXITCODE -ne 0) { throw "could not unpack $folder.tar.gz" }
        $from = Join-Path $temp $folder
        if (-not (Test-Path (Join-Path $from 'blaze.exe'))) { throw "$folder.tar.gz has no blaze.exe in it." }

        # Windows deletes no program that runs, but it renames one. The next install deletes these.
        Get-ChildItem $bin -Filter '*.replaced' | Remove-Item -Force -ErrorAction SilentlyContinue
        foreach ($file in Get-ChildItem $from -File) {
            $to = Join-Path $bin $file.Name
            if (Test-Path $to) { Move-Item $to "$to.$([Guid]::NewGuid().ToString('N')).replaced" }
            Move-Item $file.FullName $to
        }
        Get-ChildItem $bin -Filter '*.replaced' | Remove-Item -Force -ErrorAction SilentlyContinue
    } finally {
        Remove-Item -Recurse -Force $temp -ErrorAction SilentlyContinue
    }
    $says = & (Join-Path $bin 'blaze.exe') --version
    if ($LASTEXITCODE -ne 0) { throw 'blaze is installed, but does not run on this machine.' }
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
