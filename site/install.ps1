#Requires -Version 5.1
<#
.SYNOPSIS
    Installs blaze on Windows (x86-64 and ARM64).

.DESCRIPTION
    Downloads the release built for this machine (x86_64-pc-windows-msvc or
    aarch64-pc-windows-msvc) from https://blaze-releases.ix.dev (or GitHub Releases
    when -Source github is requested), verifies its SHA-256 checksum against the
    published SHA256SUMS, installs blaze.exe and its helper binaries into
    %BLAZE_HOME%\bin (default: %USERPROFILE%\.blaze\bin), syncs any bundled
    toolchain shelf, and adds that folder to the current user's PATH.

    Usage:
      irm https://ix.dev/blaze/install.ps1 | iex
      & ([scriptblock]::Create((irm https://ix.dev/blaze/install.ps1))) -Channel canary
      & ([scriptblock]::Create((irm https://ix.dev/blaze/install.ps1))) -Version 0.2
      & ([scriptblock]::Create((irm https://ix.dev/blaze/install.ps1))) -Source github

    Environment variables (matching site/install.sh):
      BLAZE_RELEASES        Base HTTPS URL laid out like https://blaze-releases.ix.dev
      BLAZE_RELEASE_SOURCE  'releases' (default, https://blaze-releases.ix.dev) or 'github'
      BLAZE_REPO            GitHub repo for -Source github (default: indexable-inc/blaze)
      BLAZE_CHANNEL         'stable' (default) or 'canary'
      BLAZE_VERSION         Specific release version (e.g. '0.2' or 'v0.2.0')
      BLAZE_HOME            Installation root (default: %USERPROFILE%\.blaze)
      BLAZE_ARCHIVE         Local .zip, .tar.gz, or .tar.xz release archive to install directly
      BLAZE_VERIFY_SIG      Set to '1' to require OpenSSH signature verification of SHA256SUMS
      BLAZE_NO_TOOLCHAIN    Set to '1' to skip initial toolchain warm-up
      BLAZE_NO_COMPLETIONS  Set to '1' to skip installing shell completions

.NOTES
    Windows (x86_64 & ARM64) tracking and community support:
      - GitHub:  https://github.com/indexable-inc/blaze/issues/1389
      - Discord: https://discord.gg/KWnzdyJpZ3
      - X:       @andrewgazelka (https://x.com/andrewgazelka)
      - Email:   andrew@ix.dev
#>
[CmdletBinding()]
param(
    [string]$Version = $env:BLAZE_VERSION,
    [string]$Channel = $env:BLAZE_CHANNEL,
    [ValidateSet('releases', 'github')]
    [string]$Source = $(if ($env:BLAZE_RELEASE_SOURCE) { $env:BLAZE_RELEASE_SOURCE } else { 'releases' }),
    [switch]$VerifySig,
    [switch]$NoToolchain,
    [switch]$NoCompletions,
    [switch]$NoPathUpdate,
    [switch]$Yes
)

$ErrorActionPreference = 'Stop'
Set-StrictMode -Version Latest

if (([Net.ServicePointManager]::SecurityProtocol -band [Net.SecurityProtocolType]::Tls12) -eq 0) {
    [Net.ServicePointManager]::SecurityProtocol = [Net.ServicePointManager]::SecurityProtocol -bor [Net.SecurityProtocolType]::Tls12
}

$Repo = if ($env:BLAZE_REPO) { $env:BLAZE_REPO } else { 'indexable-inc/blaze' }
$Releases = if ($env:BLAZE_RELEASES) { $env:BLAZE_RELEASES.TrimEnd('/') } else { 'https://blaze-releases.ix.dev' }
# Official Ed25519 release signing public key (keys/release-signing.pub; SHA256:w0E8nZs7CBtr1AJ7uCyKIsWOsKTNQrfG3ar61sNWncU).
$SigningPubKey = if ($env:BLAZE_RELEASE_SIGNING_PUBKEY) { $env:BLAZE_RELEASE_SIGNING_PUBKEY } else { 'ssh-ed25519 AAAAC3NzaC1lZDI1NTE5AAAAIMJpoalwWeJ1VzOol1EQh6vDYgcnn9fTxWWfNDzOrSJk blaze-release@ix.dev' }
$SigningIdentity = if ($env:BLAZE_RELEASE_SIGNING_IDENTITY) { $env:BLAZE_RELEASE_SIGNING_IDENTITY } else { 'blaze-release@ix.dev' }
$SigningNamespace = 'blaze-release'
$RequireSig = $VerifySig.IsPresent -or ($env:BLAZE_VERIFY_SIG -and $env:BLAZE_VERIFY_SIG -ne '0')
$ArchiveOverride = $env:BLAZE_ARCHIVE
$SkipToolchain = $NoToolchain.IsPresent -or ($env:BLAZE_NO_TOOLCHAIN -eq '1')
$SkipCompletions = $NoCompletions.IsPresent -or ($env:BLAZE_NO_COMPLETIONS -eq '1')
$null = $Yes
$IsVerbose = ($VerbosePreference -ne 'SilentlyContinue')

function Write-Utf8NoBom([string]$FilePath, [string]$Text) {
    $Utf8NoBom = New-Object System.Text.UTF8Encoding($false)
    [System.IO.File]::WriteAllText($FilePath, $Text, $Utf8NoBom)
}

function Fail([string]$Headline, [string]$Detail = '') {
    Write-Host "error: $Headline" -ForegroundColor Red
    if ($Detail) {
        foreach ($line in ($Detail -split "`r?`n")) {
            Write-Host "  $line" -ForegroundColor Red
        }
    }
    exit 1
}

function Step([string]$Msg) {
    if ($IsVerbose) {
        Write-Host "  $Msg" -ForegroundColor DarkGray
    }
}

if ($Source -eq 'releases' -and -not $Releases.StartsWith('https://')) {
    Fail "BLAZE_RELEASES is '$Releases', which is not an https:// address." `
        'A release and its checksums come from there together, so they are fetched over HTTPS only.'
}

# Normalize version / channel aliases (matching site/install.sh).
if ($Version -in @('stable', 'canary')) {
    $Channel = $Version
    $Version = ''
}
if (-not $Channel) {
    $Channel = 'stable'
}
if ($Channel -notin @('stable', 'canary')) {
    Fail "blaze has no channel '$Channel'." 'The channels are stable (the default) and canary.'
}

# Detect native Windows host architecture (including ARM64 under x64/x86 emulation).
$Arch = ''
try {
    $RtArch = [System.Runtime.InteropServices.RuntimeInformation]::OSArchitecture.ToString()
    if ($RtArch) {
        $Arch = $RtArch
    }
} catch {
    # Older .NET Framework builds without RuntimeInformation; fall through to env vars.
}
if (-not $Arch) {
    $Arch = if ($env:PROCESSOR_ARCHITEW6432) { $env:PROCESSOR_ARCHITEW6432 } else { $env:PROCESSOR_ARCHITECTURE }
}
if (-not $Arch) {
    Fail 'could not detect Windows CPU architecture.'
}

switch ($Arch.ToUpperInvariant()) {
    'AMD64' {
        $Target = 'x86_64-pc-windows-msvc'
        $Machine = 'Windows on x86-64'
    }
    'X64' {
        $Target = 'x86_64-pc-windows-msvc'
        $Machine = 'Windows on x86-64'
    }
    'ARM64' {
        $Target = 'aarch64-pc-windows-msvc'
        $Machine = 'Windows on ARM64'
    }
    default {
        Fail "blaze has no Windows build for architecture '$Arch'." `
            "Supported Windows architectures are x86-64 (AMD64) and ARM64.`nTrack Windows support: https://github.com/$Repo/issues/1389 or https://discord.gg/KWnzdyJpZ3"
    }
}

function Parse-Sha256Sums([string]$Text) {
    $Table = @{}
    foreach ($line in ($Text -split "`r?`n")) {
        $trimmed = $line.Trim()
        if (-not $trimmed) { continue }
        if ($trimmed -match '^([0-9a-fA-F]{64})\s+\*?(.+)$') {
            $Table[$Matches[2].Trim()] = $Matches[1].ToLowerInvariant()
        }
    }
    return $Table
}

function Verify-Sha256([string]$FilePath, [string]$ExpectedHash, [string]$AssetLabel) {
    Step "verifying SHA-256 of $AssetLabel"
    $GotHash = (Get-FileHash -LiteralPath $FilePath -Algorithm SHA256).Hash.ToLowerInvariant()
    if ($GotHash -ne $ExpectedHash) {
        Fail 'the download is not the file the release published, so it was not installed. Running this again downloads it again.' `
            "${AssetLabel}: sha256 $GotHash, expected $ExpectedHash"
    }
}

function Verify-OpenSshSig([string]$SigUrl, [string]$PayloadPath, [string]$WorkDir, [string]$ReleaseTag) {
    $SigPath = Join-Path $WorkDir 'SHA256SUMS.sig'
    $HasSig = $false
    try {
        Invoke-WebRequest -Uri $SigUrl -OutFile $SigPath -Headers $Headers -UseBasicParsing -TimeoutSec 60
        $HasSig = $true
    } catch {
        if ($RequireSig) {
            Fail "BLAZE_VERIFY_SIG=1 was requested, but $SigUrl could not be downloaded." $_.Exception.Message
        }
        Step "no SHA256SUMS.sig published for $ReleaseTag; verifying download with SHA256SUMS"
        return
    }
    if ($HasSig) {
        $SshKeygen = Get-Command ssh-keygen.exe -ErrorAction SilentlyContinue
        if (-not $SshKeygen) {
            $SshKeygen = Get-Command ssh-keygen -ErrorAction SilentlyContinue
        }
        if (-not $SshKeygen) {
            if ($RequireSig) {
                Fail 'BLAZE_VERIFY_SIG=1 requires ssh-keygen on PATH to verify SHA256SUMS.sig, and ssh-keygen was not found.' `
                    'Enable Windows OpenSSH Client or unset BLAZE_VERIFY_SIG.'
            }
            Step 'ssh-keygen not found; skipping OpenSSH signature verification (set BLAZE_VERIFY_SIG=1 to require it)'
            return
        }
        $AllowedPath = Join-Path $WorkDir 'allowed_signers'
        Write-Utf8NoBom -FilePath $AllowedPath -Text "$SigningIdentity $SigningPubKey`n"
        $Psi = New-Object System.Diagnostics.ProcessStartInfo
        $Psi.FileName = $SshKeygen.Source
        $Psi.Arguments = "-Y verify -f `"$AllowedPath`" -I `"$SigningIdentity`" -n `"$SigningNamespace`" -s `"$SigPath`""
        $Psi.RedirectStandardInput = $true
        $Psi.RedirectStandardOutput = $true
        $Psi.RedirectStandardError = $true
        $Psi.UseShellExecute = $false
        $Proc = [System.Diagnostics.Process]::Start($Psi)
        $PayloadBytes = [System.IO.File]::ReadAllBytes($PayloadPath)
        $Proc.StandardInput.BaseStream.Write($PayloadBytes, 0, $PayloadBytes.Length)
        $Proc.StandardInput.Close()
        $StdOut = $Proc.StandardOutput.ReadToEnd()
        $StdErr = $Proc.StandardError.ReadToEnd()
        $Proc.WaitForExit()
        if ($Proc.ExitCode -ne 0) {
            Fail "OpenSSH signature verification of SHA256SUMS failed for $ReleaseTag; refusing to install." `
                "$StdOut`n$StdErr`nExpected signer: $SigningIdentity ($SigningNamespace)"
        }
        Step "verified OpenSSH signature on SHA256SUMS ($SigningIdentity)"
    }
}

# Create isolated temp directory.
$TempDir = Join-Path ([System.IO.Path]::GetTempPath()) ("blaze-install-" + [System.Guid]::NewGuid().ToString('N'))
New-Item -ItemType Directory -Path $TempDir -Force | Out-Null

try {
    $Tag = ''
    $Shown = 'blaze'
    $AssetPath = ''
    $AssetName = ''
    $Headers = @{ 'User-Agent' = 'blaze-install-ps1' }

    if ($ArchiveOverride) {
        if (-not (Test-Path -LiteralPath $ArchiveOverride -PathType Leaf)) {
            Fail "there is no file '$ArchiveOverride' to install blaze from." `
                "BLAZE_ARCHIVE names a release archive, such as blaze-v0.2-$Target.zip or .tar.gz."
        }
        $AssetName = Split-Path -Leaf $ArchiveOverride
        Write-Host "Installing blaze from $AssetName for $Machine..."
        $AssetPath = Join-Path $TempDir $AssetName
        Copy-Item -LiteralPath $ArchiveOverride -Destination $AssetPath -Force
    } elseif ($Source -eq 'releases') {
        if ($Version) {
            $Tag = if ($Version.StartsWith('v')) { $Version } else { "v$Version" }
        } else {
            $ChannelUrl = "$Releases/channels/$Channel"
            $ChannelPath = Join-Path $TempDir 'channel'
            Step "reading $ChannelUrl"
            try {
                Invoke-WebRequest -Uri $ChannelUrl -OutFile $ChannelPath -Headers $Headers -UseBasicParsing -TimeoutSec 30
            } catch {
                Fail "which release is blaze's $Channel could not be read; is the network up?" `
                    "$($_.Exception.Message)`n$ChannelUrl"
            }
            $Named = (Get-Content -LiteralPath $ChannelPath -Raw).Trim()
            if ($Named -notmatch '^[0-9]+(\.[0-9]+){1,2}$') {
                Fail "blaze's $Channel channel names '$Named', which is not a version." $ChannelUrl
            }
            $Tag = "v$Named"
        }
        Step "release $Tag from $Releases ($Channel)"

        $SumsUrl = "$Releases/$Tag/SHA256SUMS"
        $SumsPath = Join-Path $TempDir 'SHA256SUMS'
        try {
            Invoke-WebRequest -Uri $SumsUrl -OutFile $SumsPath -Headers $Headers -UseBasicParsing -TimeoutSec 60
        } catch {
            if ($Version) {
                Fail "there is no blaze release $Version." "Releases: https://github.com/$Repo/releases"
            }
            Fail "the list of blaze's releases could not be read; is the network up?" `
                "$($_.Exception.Message)`n$SumsUrl"
        }

        Verify-OpenSshSig -SigUrl "$Releases/$Tag/SHA256SUMS.sig" -PayloadPath $SumsPath -WorkDir $TempDir -ReleaseTag $Tag

        $Sums = Parse-Sha256Sums (Get-Content -LiteralPath $SumsPath -Raw)
        $Candidates = @("blaze-$Tag-$Target.zip", "blaze-$Tag-$Target.tar.xz", "blaze-$Tag-$Target.tar.gz")
        $WantHash = ''
        foreach ($cand in $Candidates) {
            if ($Sums.ContainsKey($cand)) {
                $AssetName = $cand
                $WantHash = $Sums[$cand]
                break
            }
        }
        if (-not $AssetName) {
            Fail "blaze release $Tag has no build for $Machine ($Target) on $Releases." `
                "Its files: https://github.com/$Repo/releases/tag/$Tag`nIf a Windows archive is published only on GitHub Releases, re-run with -Source github.`nTrack Windows releases: https://github.com/$Repo/issues/1389"
        }

        $Shown = "blaze $($Tag.TrimStart('v'))"
        if (-not $Version -and $Channel -eq 'canary') {
            $Shown = "$Shown (canary)"
        }
        Write-Host "Installing $Shown for $Machine..."
        $AssetUrl = "$Releases/$Tag/$AssetName"
        $AssetPath = Join-Path $TempDir $AssetName
        Step "downloading $AssetUrl"
        try {
            Invoke-WebRequest -Uri $AssetUrl -OutFile $AssetPath -Headers $Headers -UseBasicParsing -TimeoutSec 300
        } catch {
            Fail 'the download of blaze stopped before it finished; running this again retries it.' `
                "$($_.Exception.Message)`n$AssetUrl"
        }
        Verify-Sha256 -FilePath $AssetPath -ExpectedHash $WantHash -AssetLabel $AssetName
    } else {
        # Explicit -Source github: fetch release directly from GitHub Releases and verify its .sha256.
        if ($Version) {
            $Tag = if ($Version.StartsWith('v')) { $Version } else { "v$Version" }
        } else {
            $ApiUrl = if ($Channel -eq 'canary') {
                "https://api.github.com/repos/$Repo/releases?per_page=10"
            } else {
                "https://api.github.com/repos/$Repo/releases/latest"
            }
            Step "querying $ApiUrl"
            try {
                $Resp = Invoke-RestMethod -Uri $ApiUrl -Headers $Headers -TimeoutSec 30
            } catch {
                Fail "could not query GitHub releases for $Repo." "$($_.Exception.Message)`n$ApiUrl"
            }
            if ($Channel -eq 'canary') {
                $Picked = @($Resp | Where-Object { $_.tag_name -ne 'channels' -and -not $_.draft }) | Select-Object -First 1
                if (-not $Picked) {
                    Fail "no published canary release found in $Repo."
                }
                $Tag = [string]$Picked.tag_name
            } else {
                $Tag = [string]$Resp.tag_name
            }
            if (-not $Tag) {
                Fail "could not determine release tag from $ApiUrl."
            }
        }

        $BaseUrl = "https://github.com/$Repo/releases/download/$Tag"
        $AssetName = "blaze-$Tag-$Target.zip"
        $ShaName = "$AssetName.sha256"
        $ShaUrl = "$BaseUrl/$ShaName"
        $ShaPath = Join-Path $TempDir $ShaName

        $Shown = "blaze $($Tag.TrimStart('v'))"
        if (-not $Version -and $Channel -eq 'canary') {
            $Shown = "$Shown (canary)"
        }
        Write-Host "Installing $Shown for $Machine..."
        $WantHash = ''
        Step "downloading checksum $ShaUrl"
        try {
            Invoke-WebRequest -Uri $ShaUrl -OutFile $ShaPath -Headers $Headers -UseBasicParsing -TimeoutSec 60
            $ShaText = (Get-Content -LiteralPath $ShaPath -Raw).Trim()
            if ($ShaText -match '^([0-9a-fA-F]{64})\b') {
                $WantHash = $Matches[1].ToLowerInvariant()
            } else {
                Fail "unexpected SHA-256 file format in $ShaName." $ShaText
            }
        } catch {
            # Also check combined SHA256SUMS (matching release.yaml layout).
            $SumsUrl = "$BaseUrl/SHA256SUMS"
            $SumsPath = Join-Path $TempDir 'SHA256SUMS'
            Step "trying $SumsUrl"
            try {
                Invoke-WebRequest -Uri $SumsUrl -OutFile $SumsPath -Headers $Headers -UseBasicParsing -TimeoutSec 60
            } catch {
                Fail "blaze release $Tag has no GitHub Releases build for $Machine ($AssetName)." `
                    "Check https://github.com/$Repo/releases/tag/$Tag or follow https://github.com/$Repo/issues/1389."
            }
            $Sums = Parse-Sha256Sums (Get-Content -LiteralPath $SumsPath -Raw)
            foreach ($cand in @("blaze-$Tag-$Target.zip", "blaze-$Tag-$Target.tar.xz", "blaze-$Tag-$Target.tar.gz")) {
                if ($Sums.ContainsKey($cand)) {
                    $AssetName = $cand
                    $WantHash = $Sums[$cand]
                    break
                }
            }
            if (-not $WantHash) {
                Fail "blaze release $Tag has no GitHub Releases build for $Machine ($Target)." `
                    "Check https://github.com/$Repo/releases/tag/$Tag or follow https://github.com/$Repo/issues/1389."
            }
        }

        $AssetUrl = "$BaseUrl/$AssetName"
        $AssetPath = Join-Path $TempDir $AssetName
        Step "downloading $AssetUrl"
        try {
            Invoke-WebRequest -Uri $AssetUrl -OutFile $AssetPath -Headers $Headers -UseBasicParsing -TimeoutSec 300
        } catch {
            Fail 'the download of blaze stopped before it finished; running this again retries it.' `
                "$($_.Exception.Message)`n$AssetUrl"
        }
        Verify-Sha256 -FilePath $AssetPath -ExpectedHash $WantHash -AssetLabel $AssetName
    }

    # Unpack archive (.zip via Expand-Archive, .tar.gz/.tar.xz via Windows built-in tar.exe).
    $UnpackDir = Join-Path $TempDir 'unpacked'
    New-Item -ItemType Directory -Path $UnpackDir -Force | Out-Null
    Step "extracting $AssetName"
    if ($AssetName.EndsWith('.zip', [System.StringComparison]::OrdinalIgnoreCase)) {
        Expand-Archive -LiteralPath $AssetPath -DestinationPath $UnpackDir -Force
    } elseif ($AssetName -match '\.(tar\.gz|tgz|tar\.xz)$') {
        $TarCmd = Get-Command tar.exe -ErrorAction SilentlyContinue
        if (-not $TarCmd) {
            Fail 'unpacking a .tar archive requires Windows tar.exe, which was not found on PATH.'
        }
        & $TarCmd.Source -xf $AssetPath -C $UnpackDir
        if ($LASTEXITCODE -ne 0) {
            Fail "tar.exe failed to unpack $AssetName (exit code $LASTEXITCODE)."
        }
    } else {
        Fail "unsupported archive format '$AssetName'." 'Expected a .zip or .tar.gz blaze release archive.'
    }

    # Locate folder containing blaze.exe (either top-level or single nested release folder).
    $SourceDir = $UnpackDir
    if (-not (Test-Path -LiteralPath (Join-Path $SourceDir 'blaze.exe') -PathType Leaf)) {
        $SubDirs = @(Get-ChildItem -LiteralPath $UnpackDir -Directory)
        if ($SubDirs.Count -eq 1 -and (Test-Path -LiteralPath (Join-Path $SubDirs[0].FullName 'blaze.exe') -PathType Leaf)) {
            $SourceDir = $SubDirs[0].FullName
        } else {
            Fail "$AssetName is not a blaze release archive: it contains no blaze.exe." `
                "Check https://github.com/$Repo/releases."
        }
    }

    # Determine BLAZE_HOME (%BLAZE_HOME%, else %USERPROFILE%\.blaze, else %LOCALAPPDATA%\.blaze).
    if ($env:BLAZE_HOME) {
        $BlazeHome = $env:BLAZE_HOME
    } elseif ($env:USERPROFILE) {
        $BlazeHome = Join-Path $env:USERPROFILE '.blaze'
    } elseif ($env:LOCALAPPDATA) {
        $BlazeHome = Join-Path $env:LOCALAPPDATA '.blaze'
    } else {
        Fail 'could not determine installation directory: BLAZE_HOME, USERPROFILE, and LOCALAPPDATA are all unset.'
    }

    $BinDir = Join-Path $BlazeHome 'bin'
    New-Item -ItemType Directory -Path $BinDir -Force | Out-Null

    function Install-File([string]$SrcFile, [string]$DestName) {
        $DestPath = Join-Path $BinDir $DestName
        $StagingPath = Join-Path $BinDir (".$DestName.blaze-new")
        Copy-Item -LiteralPath $SrcFile -Destination $StagingPath -Force
        if (Test-Path -LiteralPath $DestPath) {
            # Windows refuses overwriting a running executable; move the old file aside first.
            $BackupPath = "$DestPath.old"
            try {
                if (Test-Path -LiteralPath $BackupPath) {
                    Remove-Item -LiteralPath $BackupPath -Force -ErrorAction SilentlyContinue
                }
                Move-Item -LiteralPath $DestPath -Destination $BackupPath -Force
            } catch {
                Fail "could not replace $DestPath (is an older $DestName running?)." $_.Exception.Message
            }
            try {
                Move-Item -LiteralPath $StagingPath -Destination $DestPath -Force
                Remove-Item -LiteralPath $BackupPath -Force -ErrorAction SilentlyContinue
            } catch {
                Move-Item -LiteralPath $BackupPath -Destination $DestPath -Force -ErrorAction SilentlyContinue
                Fail "could not finalize installation of $DestPath." $_.Exception.Message
            }
        } else {
            Move-Item -LiteralPath $StagingPath -Destination $DestPath -Force
        }
    }

    $ExeFiles = @(Get-ChildItem -LiteralPath $SourceDir -File -Filter '*.exe')
    if (-not ($ExeFiles | Where-Object { $_.Name -ieq 'blaze.exe' })) {
        Fail 'archive is missing required binary blaze.exe.'
    }
    foreach ($Exe in $ExeFiles) {
        Step "installing $($Exe.Name) into $BinDir"
        Install-File -SrcFile $Exe.FullName -DestName $Exe.Name
    }

    $ExploreWasm = Join-Path $SourceDir 'explore-core.wasm'
    if (Test-Path -LiteralPath $ExploreWasm -PathType Leaf) {
        Step 'installing explore-core.wasm'
        Install-File -SrcFile $ExploreWasm -DestName 'explore-core.wasm'
    }

    # Sync bundled content-addressed toolchain shelf if included.
    $SrcToolchain = Join-Path $SourceDir 'toolchain'
    if (Test-Path -LiteralPath $SrcToolchain -PathType Container) {
        $DestToolchain = Join-Path $BlazeHome 'toolchain'
        New-Item -ItemType Directory -Path $DestToolchain -Force | Out-Null
        $NewCount = 0
        $KeptCount = 0
        foreach ($Item in @(Get-ChildItem -LiteralPath $SrcToolchain -File)) {
            $DestFile = Join-Path $DestToolchain $Item.Name
            if (Test-Path -LiteralPath $DestFile -PathType Leaf) {
                $KeptCount++
                continue
            }
            $TmpEntry = Join-Path $DestToolchain (".$($Item.Name).blaze-new")
            Copy-Item -LiteralPath $Item.FullName -Destination $TmpEntry -Force
            Move-Item -LiteralPath $TmpEntry -Destination $DestFile -Force
            $NewCount++
        }
        Step "synced bundled toolchain shelf in $DestToolchain ($NewCount new, $KeptCount already there)"
    }

    # Remove stale default pointer and follow canary channel in config.toml when installed via canary.
    $DefaultLink = Join-Path $BlazeHome 'default'
    if (Test-Path -LiteralPath $DefaultLink) {
        Remove-Item -LiteralPath $DefaultLink -Force -ErrorAction SilentlyContinue
    }
    if ($Channel -eq 'canary' -and -not $Version) {
        $ConfigPath = Join-Path $BlazeHome 'config.toml'
        $ConfigText = if (Test-Path -LiteralPath $ConfigPath -PathType Leaf) {
            Get-Content -LiteralPath $ConfigPath -Raw
        } else {
            ''
        }
        if ($null -eq $ConfigText) {
            $ConfigText = ''
        }
        $HasChannel = ($ConfigText -match '(?m)^[ \t]*update[ \t]*\.[ \t]*channel[ \t]*=') -or
            ($ConfigText -match '(?ms)^[ \t]*\[[ \t]*update[ \t]*\][ \t]*(#[^\r\n]*)?\r?\n(?:(?![ \t]*\[)[^\r\n]*\r?\n)*?[ \t]*channel[ \t]*=')
        if (-not $HasChannel) {
            if ($ConfigText -match '(?m)^[ \t]*\[[ \t]*update[ \t]*\][ \t]*(#[^\r\n]*)?$') {
                $Updated = [regex]::Replace(
                    $ConfigText,
                    '(?m)^([ \t]*\[[ \t]*update[ \t]*\][ \t]*(?:#[^\r\n]*)?)$',
                    "`$1`nchannel = `"canary`"",
                    1
                )
                Write-Utf8NoBom -FilePath $ConfigPath -Text $Updated
            } else {
                $Prefix = if ($ConfigText.Length -gt 0 -and -not $ConfigText.EndsWith("`n")) { "`n" } else { '' }
                $Sep = if ($ConfigText.Length -gt 0) { "`n" } else { '' }
                Write-Utf8NoBom -FilePath $ConfigPath -Text ($ConfigText + $Prefix + $Sep + "[update]`nchannel = `"canary`"`n")
            }
            Step "blaze update follows canary: [update] channel in $ConfigPath"
        }
    }

    # Update user PATH idempotently.
    $PathUpdated = $false
    if (-not $NoPathUpdate.IsPresent) {
        $UserPath = [Environment]::GetEnvironmentVariable('Path', 'User')
        $Entries = @()
        if ($UserPath) {
            $Entries = @($UserPath -split ';' | Where-Object { $_ -ne '' })
        }
        $NormalizedBin = $BinDir.TrimEnd('\')
        $AlreadyInUserPath = @($Entries | Where-Object { $_.TrimEnd('\') -ieq $NormalizedBin }).Count -gt 0
        if (-not $AlreadyInUserPath) {
            $NewUserPath = if ($Entries.Count -gt 0) { "$BinDir;$($Entries -join ';')" } else { $BinDir }
            [Environment]::SetEnvironmentVariable('Path', $NewUserPath, 'User')
            $PathUpdated = $true
        }
        $ProcEntries = @($env:Path -split ';' | Where-Object { $_ -ne '' })
        if (@($ProcEntries | Where-Object { $_.TrimEnd('\') -ieq $NormalizedBin }).Count -eq 0) {
            $env:Path = "$BinDir;$env:Path"
        }
    }

    $BlazeExe = Join-Path $BinDir 'blaze.exe'
    if ($SkipToolchain) {
        Step 'Rust (the nightly blaze pins) is downloaded at the first build'
    } else {
        Step 'checking toolchain via blaze.exe toolchain'
        $PrevEap = $ErrorActionPreference
        $ErrorActionPreference = 'Continue'
        try {
            $TcOut = (& $BlazeExe toolchain 2>&1 | Out-String).Trim()
            $TcCode = $LASTEXITCODE
        } finally {
            $ErrorActionPreference = $PrevEap
        }
        if ($TcCode -ne 0) {
            Fail 'blaze is installed, but the Rust it builds with could not be prepared; the first build tries again.' $TcOut
        }
        if ($TcOut) {
            Step $TcOut
        }
    }

    if (-not $SkipCompletions) {
        $PrevEap = $ErrorActionPreference
        $ErrorActionPreference = 'Continue'
        try {
            & $BlazeExe completions --install 2>&1 | Out-Null
            if ($LASTEXITCODE -eq 0) {
                Step 'installed shell completions'
            }
        } catch {
            # Best-effort, matching site/install.sh.
        } finally {
            $ErrorActionPreference = $PrevEap
        }
    }

    # Check for MSVC C/C++ build tools (cl.exe or vswhere.exe), matching install.sh's cc check.
    $LinkerNote = ''
    $HasMsvc = $null -ne (Get-Command cl.exe -ErrorAction SilentlyContinue)
    if (-not $HasMsvc -and ${env:ProgramFiles(x86)}) {
        $VsWhere = Join-Path ${env:ProgramFiles(x86)} 'Microsoft Visual Studio\Installer\vswhere.exe'
        if (Test-Path -LiteralPath $VsWhere -PathType Leaf) {
            $PrevEap = $ErrorActionPreference
            $ErrorActionPreference = 'Continue'
            try {
                $VsInstall = (& $VsWhere -latest -products * -requiresAny -requires Microsoft.VisualStudio.Component.VC.Tools.x86.x64 Microsoft.VisualStudio.Component.VC.Tools.ARM64 -property installationPath 2>$null | Out-String).Trim()
            } finally {
                $ErrorActionPreference = $PrevEap
            }
            if ($VsInstall) {
                $HasMsvc = $true
            }
        }
    }
    if (-not $HasMsvc) {
        $LinkerNote = "Native C/C++ crates need Visual Studio Build Tools (MSVC). Install them if needed:`n`n    winget install Microsoft.VisualStudio.2022.BuildTools"
    }

    Write-Host ''
    Write-Host "$Shown is installed at $BlazeExe" -ForegroundColor Green
    if ($LinkerNote) {
        Write-Host ''
        Write-Host $LinkerNote
    }
    if ($PathUpdated) {
        Write-Host "Added $BinDir to your user PATH. Open a new terminal for PATH changes to apply everywhere."
    }
    Write-Host ''
    Write-Host 'In a Rust project, run:'
    Write-Host ''
    Write-Host '    blaze run'
} finally {
    if (Test-Path -LiteralPath $TempDir) {
        Remove-Item -LiteralPath $TempDir -Recurse -Force -ErrorAction SilentlyContinue
    }
}
