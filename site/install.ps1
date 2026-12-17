#Requires -Version 5.1
<#
.SYNOPSIS
    Installs blaze on Windows (x86-64 and ARM64).

.DESCRIPTION
    Streams the single-file gzipped release binary built for this machine
    (x86_64-pc-windows-msvc or aarch64-pc-windows-msvc) from https://blaze-releases.ix.dev
    (or GitHub Releases when -Source github is requested), verifies its SHA-256 checksum
    against the published SHA256SUMS, promotes blaze.exe and its helper binaries atomically
    into -InstallDir (or %BLAZE_HOME%\bin, default: %USERPROFILE%\.blaze\bin) using an
    immutable release directory and locked-exe .old swap, invokes `blaze.exe sysroot fetch`
    to stream the pre-indexed BZEX01/BZWC01 std/bstd sysroot bundle straight into
    %BLAZE_HOME%\store (using HTTP Range partial-segment pulls when a store already exists;
    falling back to .zip/.tar.xz/.tar.gz strictly for legacy pre-BZEX01 releases), and
    idempotently registers the install folder in the current user's PATH.

    Usage:
      irm https://ix.dev/blaze/install.ps1 | iex
      & ([scriptblock]::Create((irm https://ix.dev/blaze/install.ps1))) -Channel canary
      & ([scriptblock]::Create((irm https://ix.dev/blaze/install.ps1))) -Version 0.2
      & ([scriptblock]::Create((irm https://ix.dev/blaze/install.ps1))) -InstallDir C:\tools\blaze
      & ([scriptblock]::Create((irm https://ix.dev/blaze/install.ps1))) -Source github

    Environment variables (matching site/install.sh):
      BLAZE_RELEASES        Base HTTPS URL laid out like https://blaze-releases.ix.dev
      BLAZE_RELEASE_SOURCE  'releases' (default, https://blaze-releases.ix.dev) or 'github'
      BLAZE_REPO            GitHub repo for -Source github (default: indexable-inc/blaze)
      BLAZE_CHANNEL         'stable' (default) or 'canary'
      BLAZE_VERSION         Specific release version (e.g. '0.2' or 'v0.2.0')
      BLAZE_HOME            Installation root (default: %USERPROFILE%\.blaze)
      BLAZE_INSTALL_DIR     Override binary install directory (same as -InstallDir)
      BLAZE_ARCHIVE         Local .exe.gz, .exe, or legacy .zip/.tar.gz/.tar.xz release asset (same as -Archive)
      BLAZE_NO_TOOLCHAIN    Set to '1' to skip BZEX01 sysroot streaming during install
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
    [string]$InstallDir = $env:BLAZE_INSTALL_DIR,
    [ValidateSet('releases', 'github')]
    [string]$Source = $(if ($env:BLAZE_RELEASE_SOURCE) { $env:BLAZE_RELEASE_SOURCE } else { 'releases' }),
    [switch]$NoToolchain,
    [switch]$NoCompletions,
    [switch]$NoPathUpdate,
    [switch]$Yes,
    [string]$Archive = $env:BLAZE_ARCHIVE
)

$ErrorActionPreference = 'Stop'
Set-StrictMode -Version Latest

if (([Net.ServicePointManager]::SecurityProtocol -band [Net.SecurityProtocolType]::Tls12) -eq 0) {
    [Net.ServicePointManager]::SecurityProtocol = [Net.ServicePointManager]::SecurityProtocol -bor [Net.SecurityProtocolType]::Tls12
}

$Repo = if ($env:BLAZE_REPO) { $env:BLAZE_REPO } else { 'indexable-inc/blaze' }
$Releases = if ($env:BLAZE_RELEASES) { $env:BLAZE_RELEASES.TrimEnd('/') } else { 'https://blaze-releases.ix.dev' }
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

if (-not $Archive -and $Source -eq 'github' -and $Repo -notmatch '\A[a-z0-9_-]+/[a-z0-9_-][a-z0-9_.-]*\z') {
    Fail 'BLAZE_REPO must be a GitHub owner/repository.'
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
$Channel = $Channel.ToLowerInvariant()
if ($Version -and $Version -cnotmatch '\Av?[0-9]+(\.[0-9]+){1,2}\z') {
    Fail "invalid blaze version '$Version'." 'Use a version such as 0.2 or v0.2.0.'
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

function Test-Sha256Hex([string]$Value) {
    return [bool]($Value -match '^[0-9a-f]{64}$')
}

function Parse-Sha256Sums([string]$Text) {
    $Table = @{}
    foreach ($line in ($Text -split "`r?`n")) {
        $trimmed = $line.Trim()
        if (-not $trimmed) { continue }
        if ($trimmed -match '^([0-9a-fA-F]{64})\s+\*?(.+)$') {
            $Name = $Matches[2].Trim()
            $Digest = $Matches[1].ToLowerInvariant()
            if ($Table.ContainsKey($Name) -and $Table[$Name] -ne $Digest) {
                Fail "conflicting SHA-256 entries for $Name."
            }
            $Table[$Name] = $Digest
        }
    }
    return $Table
}

function Verify-Sha256([string]$FilePath, [string]$ExpectedHash, [string]$AssetLabel) {
    if (-not (Test-Sha256Hex $ExpectedHash)) {
        Fail "invalid SHA-256 entry in SHA256SUMS for $AssetLabel." $ExpectedHash
    }
    Step "verifying SHA-256 of $AssetLabel"
    $GotHash = (Get-FileHash -LiteralPath $FilePath -Algorithm SHA256).Hash.ToLowerInvariant()
    if ($GotHash -ne $ExpectedHash) {
        Fail 'the download is not the file the release published, so it was not installed. Running this again downloads it again.' `
            "${AssetLabel}: sha256 $GotHash, expected $ExpectedHash"
    }
}

# Check every hop before issuing its request, including GitHub asset redirects on PS 5.1.
function Open-ReleaseResponse([Uri]$Uri, [int]$TimeoutSec) {
    for ($Hop = 0; $Hop -le 10; $Hop++) {
        if (-not $Uri.IsAbsoluteUri -or $Uri.Scheme -ne 'https') {
            throw "Expected an HTTPS release URL, got $Uri"
        }
        $Request = [Net.HttpWebRequest]::Create($Uri)
        $Request.UserAgent = 'blaze-install-ps1'
        $Request.Timeout = $Request.ReadWriteTimeout = 1000 * $TimeoutSec
        $Request.AllowAutoRedirect = $false
        $Response = $Request.GetResponse()
        $Status = [int]$Response.StatusCode
        if ($Status -eq 200) { return $Response }
        try {
            $Location = $Response.Headers['Location']
            if ($Status -notin @(301, 302, 303, 307, 308) -or -not $Location) {
                throw "Unexpected HTTP status $Status for $Uri"
            }
            $Uri = [Uri]::new($Uri, $Location)
        } finally {
            $Response.Dispose()
        }
    }
    throw "Too many redirects downloading $Uri"
}

function Save-ReleaseFile([Uri]$Uri, [string]$OutFile, [int]$TimeoutSec) {
    $Response = Open-ReleaseResponse $Uri $TimeoutSec
    try {
        $OutputFile = [IO.File]::Create($OutFile)
        try {
            $Response.GetResponseStream().CopyTo($OutputFile)
        } finally {
            $OutputFile.Dispose()
        }
    } finally {
        $Response.Dispose()
    }
}

function Expand-GzipFile([string]$SourcePath, [string]$DestinationPath) {
    $InStream = [System.IO.File]::OpenRead($SourcePath)
    try {
        $GzStream = New-Object System.IO.Compression.GZipStream($InStream, [System.IO.Compression.CompressionMode]::Decompress)
        try {
            $OutStream = [System.IO.File]::Create($DestinationPath)
            try {
                $GzStream.CopyTo($OutStream)
            } finally {
                $OutStream.Dispose()
            }
        } finally {
            $GzStream.Dispose()
        }
    } finally {
        $InStream.Dispose()
    }
}

function Stream-GzipBinary(
    [string]$Url,
    [string]$Label,
    [string]$WantExeSha256,
    [string]$WantGzSha256,
    [string]$DestPath,
    [string]$ScratchDir
) {
    if ($WantExeSha256) {
        if (-not (Test-Sha256Hex $WantExeSha256)) {
            Fail "invalid SHA-256 entry in SHA256SUMS for $Label." $WantExeSha256
        }
        Step "streaming $Label"
        $Resp = $null
        try {
            $Resp = Open-ReleaseResponse $Url 300
            $RespStream = $Resp.GetResponseStream()
            try {
                $GzStream = New-Object System.IO.Compression.GZipStream($RespStream, [System.IO.Compression.CompressionMode]::Decompress)
                try {
                    $OutStream = [System.IO.File]::Create($DestPath)
                    try {
                        $GzStream.CopyTo($OutStream)
                    } finally {
                        $OutStream.Dispose()
                    }
                } finally {
                    $GzStream.Dispose()
                }
            } finally {
                $RespStream.Dispose()
            }
        } catch {
            Remove-Item -LiteralPath $DestPath -Force -ErrorAction SilentlyContinue
            Fail "streaming $Label stopped before it finished; running this again retries it." `
                "$($_.Exception.Message)`n$Url"
        } finally {
            if ($null -ne $Resp) { $Resp.Dispose() }
        }
        if (-not (Test-Path -LiteralPath $DestPath -PathType Leaf) -or (Get-Item -LiteralPath $DestPath).Length -eq 0) {
            Remove-Item -LiteralPath $DestPath -Force -ErrorAction SilentlyContinue
            Fail "streaming $Label produced an empty file; running this again retries it." $Url
        }
        Verify-Sha256 -FilePath $DestPath -ExpectedHash $WantExeSha256 -AssetLabel $Label
        return
    }

    if (-not $WantGzSha256 -or -not (Test-Sha256Hex $WantGzSha256)) {
        Fail "missing valid SHA-256 entry in SHA256SUMS for $Label."
    }
    $TmpGz = Join-Path $ScratchDir $Label
    Step "downloading $Label"
    try {
        Save-ReleaseFile -Uri $Url -OutFile $TmpGz -TimeoutSec 300
    } catch {
        Fail "downloading $Label stopped before it finished; running this again retries it." `
            "$($_.Exception.Message)`n$Url"
    }
    Verify-Sha256 -FilePath $TmpGz -ExpectedHash $WantGzSha256 -AssetLabel $Label
    Expand-GzipFile -SourcePath $TmpGz -DestinationPath $DestPath
    Remove-Item -LiteralPath $TmpGz -Force -ErrorAction SilentlyContinue
}

function Stream-SidecarBinaries(
    [string]$BaseUrl,
    [string]$TagName,
    [string]$TargetTriple,
    [hashtable]$SumsTable,
    [string]$StagedRoot,
    [string]$ScratchDir
) {
    foreach ($Helper in @('blaze-launcher', 'blaze-fact-shim')) {
        $HelperExeBase = "$Helper-$TagName-$TargetTriple.exe"
        $HelperExeGz = "$HelperExeBase.gz"
        $HelperNoExtBase = "$Helper-$TagName-$TargetTriple"
        $HelperNoExtGz = "$HelperNoExtBase.gz"

        $GzAsset = ''
        $WantExe = ''
        $WantGz = ''
        if ($SumsTable.ContainsKey($HelperExeGz)) {
            $GzAsset = $HelperExeGz
            $WantGz = $SumsTable[$HelperExeGz]
            if ($SumsTable.ContainsKey($HelperExeBase)) {
                $WantExe = $SumsTable[$HelperExeBase]
            }
        } elseif ($SumsTable.ContainsKey($HelperNoExtGz)) {
            $GzAsset = $HelperNoExtGz
            $WantGz = $SumsTable[$HelperNoExtGz]
            if ($SumsTable.ContainsKey($HelperNoExtBase)) {
                $WantExe = $SumsTable[$HelperNoExtBase]
            }
        }
        if ($GzAsset) {
            Stream-GzipBinary `
                -Url "$BaseUrl/$GzAsset" `
                -Label $GzAsset `
                -WantExeSha256 $WantExe `
                -WantGzSha256 $WantGz `
                -DestPath (Join-Path $StagedRoot "$Helper.exe") `
                -ScratchDir $ScratchDir
        }
    }
}

function Assert-ReleasePath([string]$Name) {
    $Relative = $Name.Replace('\', '/') -replace '^(\./)+', ''
    if ($Relative -eq '' -and $Name -eq './') { return }
    foreach ($Part in ($Relative.TrimEnd('/') -split '/')) {
        if ($Part -match '[\x00-\x1f:*?"<>|]|[. ]\z|\A(CON|PRN|AUX|NUL|COM[1-9]|LPT[1-9])(\.|\z)' -or -not $Part) {
            Fail "invalid release archive path '$Name'."
        }
    }
}

function Expand-LegacyArchive([string]$ArchivePath, [string]$ArchiveName, [string]$UnpackRoot) {
    Step "extracting legacy archive $ArchiveName"
    if ($ArchiveName.EndsWith('.zip', [System.StringComparison]::OrdinalIgnoreCase)) {
        Add-Type -AssemblyName System.IO.Compression.FileSystem
        $Zip = [IO.Compression.ZipFile]::OpenRead($ArchivePath)
        try {
            foreach ($Entry in $Zip.Entries) { Assert-ReleasePath $Entry.FullName }
            [IO.Compression.ZipFileExtensions]::ExtractToDirectory($Zip, $UnpackRoot)
        } finally {
            $Zip.Dispose()
        }
    } elseif ($ArchiveName -match '\.(tar\.gz|tgz|tar\.xz)$') {
        $TarCmd = Get-Command tar.exe -ErrorAction SilentlyContinue
        if (-not $TarCmd) {
            Fail 'unpacking a .tar archive requires Windows tar.exe, which was not found on PATH.'
        }
        $Names = @(& $TarCmd.Source -tf $ArchivePath)
        if ($LASTEXITCODE -ne 0) { Fail "tar.exe failed to list $ArchiveName." }
        foreach ($Name in $Names) { Assert-ReleasePath $Name }
        $Entries = @(& $TarCmd.Source -tvf $ArchivePath)
        if ($LASTEXITCODE -ne 0 -or $Entries.Count -ne $Names.Count) {
            Fail "tar.exe failed to read entry types for $ArchiveName."
        }
        foreach ($Entry in $Entries) {
            if ($Entry -cnotmatch '^[-d]' -or $Entry -match ' link to ') {
                Fail "expected only regular files and directories in $ArchiveName." $Entry
            }
        }
        & $TarCmd.Source -xf $ArchivePath -C $UnpackRoot
        if ($LASTEXITCODE -ne 0) {
            Fail "tar.exe failed to unpack $ArchiveName (exit code $LASTEXITCODE)."
        }
    } else {
        Fail "unsupported archive format '$ArchiveName'." `
            'Expected a .exe.gz, .exe, or legacy .zip/.tar.gz/.tar.xz blaze release asset.'
    }

    if (Test-Path -LiteralPath (Join-Path $UnpackRoot 'blaze.exe') -PathType Leaf) {
        return $UnpackRoot
    }
    $SubDirs = @(Get-ChildItem -LiteralPath $UnpackRoot -Directory)
    if ($SubDirs.Count -eq 1 -and (Test-Path -LiteralPath (Join-Path $SubDirs[0].FullName 'blaze.exe') -PathType Leaf)) {
        return $SubDirs[0].FullName
    }
    Fail "$ArchiveName is not a blaze release archive: it contains no blaze.exe." `
        "Check https://github.com/$Repo/releases."
}

# Create isolated temp directory.
$TempDir = Join-Path ([System.IO.Path]::GetTempPath()) ("blaze-install-" + [System.Guid]::NewGuid().ToString('N'))
$StagedDir = Join-Path $TempDir 'staged'
New-Item -ItemType Directory -Path $TempDir | Out-Null

try {
    New-Item -ItemType Directory -Path $StagedDir | Out-Null
    $Tag = ''
    $Shown = 'blaze'
    $InstallMode = 'stream'
    $ReleaseBaseUrl = ''
    $SysrootAsset = ''
    $WantSysrootSha = ''
    $SourceDir = $StagedDir

    if ($Archive) {
        $ArchiveOverride = $Archive
        if (-not (Test-Path -LiteralPath $ArchiveOverride -PathType Leaf)) {
            Fail "there is no file '$ArchiveOverride' to install blaze from." `
                "BLAZE_ARCHIVE names a single-file blaze-<ver>-$Target.exe.gz stream, blaze.exe binary, or legacy .zip/.tar.xz/.tar.gz archive."
        }
        $ArchiveOverride = (Get-Item -LiteralPath $ArchiveOverride -Force).FullName
        $AssetName = Split-Path -Leaf $ArchiveOverride
        Write-Host "Installing blaze from $AssetName for $Machine..."
        if ($AssetName -match '\.(zip|tar\.gz|tgz|tar\.xz)$') {
            $InstallMode = 'archive'
            $UnpackDir = Join-Path $TempDir 'unpacked'
            New-Item -ItemType Directory -Path $UnpackDir -Force | Out-Null
            $SourceDir = Expand-LegacyArchive -ArchivePath $ArchiveOverride -ArchiveName $AssetName -UnpackRoot $UnpackDir
        } elseif ($AssetName.EndsWith('.gz', [System.StringComparison]::OrdinalIgnoreCase)) {
            $InstallMode = 'stream'
            Expand-GzipFile -SourcePath $ArchiveOverride -DestinationPath (Join-Path $StagedDir 'blaze.exe')
        } elseif ($AssetName.EndsWith('.exe', [System.StringComparison]::OrdinalIgnoreCase)) {
            $InstallMode = 'stream'
            Copy-Item -LiteralPath $ArchiveOverride -Destination (Join-Path $StagedDir 'blaze.exe') -Force
        } else {
            Fail "unsupported BLAZE_ARCHIVE format '$AssetName'." `
                'Expected a .exe.gz, .exe, .zip, .tar.gz, or .tar.xz blaze release asset.'
        }
    } else {
        # Resolve release tag + SHA256SUMS from https://blaze-releases.ix.dev (default) or GitHub Releases.
        if ($Source -eq 'releases') {
            $ReleaseUri = $Releases -as [Uri]
            if (-not $ReleaseUri -or -not $ReleaseUri.IsAbsoluteUri -or $ReleaseUri.Scheme -ne 'https' -or
                -not $ReleaseUri.Host -or $ReleaseUri.Query -or $ReleaseUri.Fragment -or $ReleaseUri.UserInfo) {
                Fail "BLAZE_RELEASES is '$Releases', which is not an https:// address." `
                    'A release and its checksums come from there together, so they are fetched over HTTPS only.'
            }
            if ($Version) {
                $Tag = if ($Version.StartsWith('v')) { $Version } else { "v$Version" }
            } else {
                $ChannelUrl = "$Releases/channels/$Channel"
                $ChannelPath = Join-Path $TempDir 'channel'
                Step "reading $ChannelUrl"
                try {
                    Save-ReleaseFile -Uri $ChannelUrl -OutFile $ChannelPath -TimeoutSec 30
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
            $ReleaseBaseUrl = "$Releases/$Tag"
        } else {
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
                    $ApiPath = Join-Path $TempDir "release.json"
                    Save-ReleaseFile -Uri $ApiUrl -OutFile $ApiPath -TimeoutSec 30
                    $Resp = Get-Content -LiteralPath $ApiPath -Raw -Encoding UTF8 | ConvertFrom-Json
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
                if ($Tag -cnotmatch '\Av[0-9]+(\.[0-9]+){1,2}\z') {
                    Fail "invalid blaze release tag '$Tag' from $ApiUrl."
                }
            }
            $ReleaseBaseUrl = "https://github.com/$Repo/releases/download/$Tag"
        }

        $Shown = "blaze $($Tag.TrimStart('v'))"
        if (-not $Version -and $Channel -eq 'canary') {
            $Shown = "$Shown (canary)"
        }

        $SumsUrl = "$ReleaseBaseUrl/SHA256SUMS"
        $SumsPath = Join-Path $TempDir 'SHA256SUMS'
        $Sums = @{}
        $HaveSums = $false
        try {
            Save-ReleaseFile -Uri $SumsUrl -OutFile $SumsPath -TimeoutSec 60
            $Sums = Parse-Sha256Sums (Get-Content -LiteralPath $SumsPath -Raw)
            $HaveSums = $true
        } catch {
            if ($Source -eq 'releases') {
                if ($Version) {
                    Fail "there is no blaze release $Version." "Releases: https://github.com/$Repo/releases"
                }
                Fail "the list of blaze's releases could not be read; is the network up?" `
                    "$($_.Exception.Message)`n$SumsUrl"
            }
        }

        # Prefer canonical streaming single-file `.exe.gz` + BZEX01 sysroot (matching site/install.sh).
        $ExeBase = "blaze-$Tag-$Target.exe"
        $ExeGzAsset = "$ExeBase.gz"
        $NoExtBase = "blaze-$Tag-$Target"
        $NoExtGzAsset = "$NoExtBase.gz"

        $StreamAsset = ''
        $WantExeSha = ''
        $WantGzSha = ''
        if ($HaveSums -and $Sums.ContainsKey($ExeGzAsset)) {
            $StreamAsset = $ExeGzAsset
            $WantGzSha = $Sums[$ExeGzAsset]
            if ($Sums.ContainsKey($ExeBase)) {
                $WantExeSha = $Sums[$ExeBase]
            }
        } elseif ($HaveSums -and $Sums.ContainsKey($NoExtGzAsset)) {
            $StreamAsset = $NoExtGzAsset
            $WantGzSha = $Sums[$NoExtGzAsset]
            if ($Sums.ContainsKey($NoExtBase)) {
                $WantExeSha = $Sums[$NoExtBase]
            }
        }

        if ($StreamAsset) {
            $InstallMode = 'stream'
            Write-Host "Installing $Shown for $Machine..."
            Stream-GzipBinary `
                -Url "$ReleaseBaseUrl/$StreamAsset" `
                -Label $StreamAsset `
                -WantExeSha256 $WantExeSha `
                -WantGzSha256 $WantGzSha `
                -DestPath (Join-Path $StagedDir 'blaze.exe') `
                -ScratchDir $TempDir

            Stream-SidecarBinaries `
                -BaseUrl $ReleaseBaseUrl `
                -TagName $Tag `
                -TargetTriple $Target `
                -SumsTable $Sums `
                -StagedRoot $StagedDir `
                -ScratchDir $TempDir

            $SysrootAsset = "sysroot-$Tag-$Target.bzex01"
            if ($Sums.ContainsKey($SysrootAsset)) {
                $WantSysrootSha = $Sums[$SysrootAsset]
            }
        } else {
            # Legacy fallback ONLY for pre-BZEX01 releases published as .zip/.tar.xz/.tar.gz.
            $AssetName = ''
            $WantArcHash = ''
            if ($HaveSums) {
                foreach ($Cand in @(
                    "blaze-$Tag-$Target.zip",
                    "blaze-$Tag-$Target.tar.xz",
                    "blaze-$Tag-$Target.tar.gz"
                )) {
                    if ($Sums.ContainsKey($Cand)) {
                        $AssetName = $Cand
                        $WantArcHash = $Sums[$Cand]
                        break
                    }
                }
            } elseif ($Source -eq 'github') {
                $AssetName = "blaze-$Tag-$Target.zip"
                $ShaName = "$AssetName.sha256"
                $ShaPath = Join-Path $TempDir $ShaName
                try {
                    Save-ReleaseFile -Uri "$ReleaseBaseUrl/$ShaName" -OutFile $ShaPath -TimeoutSec 60
                    $ShaText = (Get-Content -LiteralPath $ShaPath -Raw).Trim()
                    if ($ShaText -match ('\A([0-9a-f]{64})(?:[ \t]+\*?' + [regex]::Escape($AssetName) + ')?\z')) {
                        $WantArcHash = $Matches[1].ToLowerInvariant()
                    } else {
                        Fail "unexpected SHA-256 file format in $ShaName." $ShaText
                    }
                } catch {
                    Fail "blaze release $Tag has no GitHub Releases build for $Machine ($Target)." `
                        "Check https://github.com/$Repo/releases/tag/$Tag or follow https://github.com/$Repo/issues/1389."
                }
            }

            if (-not $AssetName -or -not $WantArcHash) {
                Fail "blaze release $Tag has no build ($ExeGzAsset or legacy archive) for $Machine ($Target)." `
                    "Its files: https://github.com/$Repo/releases/tag/$Tag`nTrack Windows releases: https://github.com/$Repo/issues/1389"
            }

            $InstallMode = 'archive'
            Write-Host "Installing $Shown for $Machine..."
            $AssetUrl = "$ReleaseBaseUrl/$AssetName"
            $AssetPath = Join-Path $TempDir $AssetName
            Step "downloading legacy archive $AssetUrl"
            try {
                Save-ReleaseFile -Uri $AssetUrl -OutFile $AssetPath -TimeoutSec 300
            } catch {
                Fail 'the download of blaze stopped before it finished; running this again retries it.' `
                    "$($_.Exception.Message)`n$AssetUrl"
            }
            Verify-Sha256 -FilePath $AssetPath -ExpectedHash $WantArcHash -AssetLabel $AssetName
            $UnpackDir = Join-Path $TempDir 'unpacked'
            New-Item -ItemType Directory -Path $UnpackDir -Force | Out-Null
            $SourceDir = Expand-LegacyArchive -ArchivePath $AssetPath -ArchiveName $AssetName -UnpackRoot $UnpackDir
        }
    }

    $StagedBlaze = Join-Path $SourceDir 'blaze.exe'
    if (-not (Test-Path -LiteralPath $StagedBlaze -PathType Leaf)) {
        Fail 'staged blaze.exe binary is missing.'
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

    # Resolve relative paths against PowerShell's location before calling .NET file APIs.
    $BlazeHome = $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($BlazeHome)
    $BinDir = if ($InstallDir) {
        $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($InstallDir)
    } else { Join-Path $BlazeHome 'bin' }
    if (-not $NoPathUpdate.IsPresent -and $BinDir.Contains(';')) {
        Fail "cannot add '$BinDir' to PATH because it contains a semicolon."
    }
    New-Item -ItemType Directory -Path $BinDir -Force | Out-Null

    function Install-File([string]$SrcFile, [string]$DestName) {
        $DestPath = Join-Path $BinDir $DestName
        if (Test-Path -LiteralPath $DestPath -PathType Container) {
            Fail "cannot replace directory '$DestPath' with a file."
        }
        $Nonce = [Guid]::NewGuid().ToString('N')
        $StagingPath = Join-Path $BinDir (".$DestName.$PID.$Nonce.blaze-new")
        $BackupPath = "$DestPath.$PID.$Nonce.old"
        try {
            [IO.File]::Copy($SrcFile, $StagingPath)
            # Only reap legacy backups and the two PID/nonce formats used by this installer.
            # Renaming preserves the executable's timestamp, so age alone cannot rule out a live install.
            $StaleCutoff = [DateTime]::UtcNow.AddMinutes(-5)
            $BackupPattern = '\A' + [regex]::Escape($DestName) + '(?:\.([0-9]{1,10})\.(?:[0-9a-f]{8}|[0-9a-f]{32}))?\.old\z'
            foreach ($Stale in @(Get-ChildItem -LiteralPath $BinDir -File -Filter "$DestName*.old" -ErrorAction SilentlyContinue)) {
                if ($Stale.LastWriteTimeUtc -lt $StaleCutoff -and $Stale.Name -match $BackupPattern) {
                    if ($Matches.ContainsKey(1)) {
                        $OwnerId = 0
                        if (-not [int]::TryParse($Matches[1], [ref]$OwnerId)) { continue }
                        if (Get-Process -Id $OwnerId -ErrorAction SilentlyContinue) { continue }
                    }
                    Remove-Item -LiteralPath $Stale.FullName -Force -ErrorAction SilentlyContinue
                }
            }
            if (-not [IO.File]::Exists($DestPath)) {
                [IO.File]::Move($StagingPath, $DestPath)
                return
            }
            # A running executable may allow rename but refuse overwrite.
            [IO.File]::Move($DestPath, $BackupPath)
            try {
                [IO.File]::Move($StagingPath, $DestPath)
            } catch {
                $InstallError = $_.Exception.Message
                try {
                    [IO.File]::Move($BackupPath, $DestPath)
                } catch {
                    Fail "could not install $DestPath or restore $BackupPath." "$InstallError`n$($_.Exception.Message)"
                }
                Fail "could not finalize installation of $DestPath." $InstallError
            }
            # A later install can retry cleanup once the executable is unlocked.
            Remove-Item -LiteralPath $BackupPath -Force -ErrorAction SilentlyContinue
        } finally {
            if ([IO.File]::Exists($StagingPath)) {
                Remove-Item -LiteralPath $StagingPath -Force -ErrorAction Continue
            }
        }
    }

    # Resolve blaze version string for immutable release-dir promotion (matching site/install.sh).
    $BlazeVer = ''
    if ($Tag) {
        $BlazeVer = $Tag.TrimStart('v')
    } else {
        $PrevEap = $ErrorActionPreference
        $ErrorActionPreference = 'Continue'
        try {
            $VerLine = (& $StagedBlaze --version 2>$null | Select-Object -First 1)
            if ($LASTEXITCODE -eq 0 -and $VerLine -and ($VerLine -match '^\S+\s+(\S+)')) {
                $BlazeVer = $Matches[1]
            }
        } catch {
            # Best-effort version probe.
        } finally {
            $ErrorActionPreference = $PrevEap
        }
    }

    # Attempt immutable binary-generation promotion via `blaze.exe self promote` when installing into
    # default %BLAZE_HOME%\bin, falling back cleanly to immutable release-dir + locked-exe .old swap
    # (for custom -InstallDir or unprivileged Windows hosts without symlink privilege).
    $Promoted = $false
    if (-not $InstallDir) {
        $PrevEap = $ErrorActionPreference
        $PrevBlazeHome = $env:BLAZE_HOME
        $ErrorActionPreference = 'Continue'
        try {
            & $StagedBlaze self --help 2>&1 | Out-Null
            if ($LASTEXITCODE -eq 0) {
                Step 'promoting blaze.exe to an immutable binary generation'
                $PromoteArgs = @('self', 'promote', $StagedBlaze, '--verified')
                if ($BlazeVer) { $PromoteArgs += @('--version', $BlazeVer) }
                $StagedLauncher = Join-Path $SourceDir 'blaze-launcher.exe'
                $StagedShim = Join-Path $SourceDir 'blaze-fact-shim.exe'
                if (Test-Path -LiteralPath $StagedLauncher -PathType Leaf) {
                    $PromoteArgs += @('--launcher', $StagedLauncher)
                }
                if (Test-Path -LiteralPath $StagedShim -PathType Leaf) {
                    $PromoteArgs += @('--fact-shim', $StagedShim)
                }
                $env:BLAZE_HOME = $BlazeHome
                & $StagedBlaze @PromoteArgs 2>&1 | Out-Null
                if ($LASTEXITCODE -eq 0 -and (Test-Path -LiteralPath (Join-Path $BinDir 'blaze.exe') -PathType Leaf)) {
                    $Promoted = $true
                } else {
                    Step 'self promote unavailable on this host; falling back to immutable release-dir + .old swap'
                }
            }
        } catch {
            Step 'self promote unavailable on this host; falling back to immutable release-dir + .old swap'
        } finally {
            $ErrorActionPreference = $PrevEap
            if ($null -eq $PrevBlazeHome) {
                Remove-Item Env:BLAZE_HOME -ErrorAction SilentlyContinue
            } else {
                $env:BLAZE_HOME = $PrevBlazeHome
            }
        }
    }

    $ExeFiles = @(Get-ChildItem -LiteralPath $SourceDir -File -Filter '*.exe')
    if (-not ($ExeFiles | Where-Object { $_.Name -ieq 'blaze.exe' })) {
        Fail 'staged release is missing required binary blaze.exe.'
    }
    # Keep installation and verbose output independent of filesystem order and culture.
    [Array]::Sort([string[]]@($ExeFiles | ForEach-Object { $_.Name }), $ExeFiles, [StringComparer]::Ordinal)

    if (-not $Promoted) {
        # Stage a content-addressed immutable release directory under %BLAZE_HOME%\releases\<id>.
        $BlazeSha8 = (Get-FileHash -LiteralPath $StagedBlaze -Algorithm SHA256).Hash.ToLowerInvariant().Substring(0, 8)
        $ReleaseKey = if ($BlazeVer) {
            ($BlazeVer -replace '[^0-9A-Za-z._-]', '_') + '-' + $BlazeSha8
        } else {
            $BlazeSha8
        }
        $ReleasesDir = Join-Path $BlazeHome 'releases'
        $ReleaseDir = Join-Path $ReleasesDir $ReleaseKey
        if (-not (Test-Path -LiteralPath $ReleaseDir -PathType Container)) {
            New-Item -ItemType Directory -Path $ReleasesDir -Force | Out-Null
            $StageRelDir = Join-Path $ReleasesDir (".$ReleaseKey.$PID." + [System.Guid]::NewGuid().ToString('N').Substring(0, 8) + '.new')
            New-Item -ItemType Directory -Path $StageRelDir -Force | Out-Null
            try {
                foreach ($Exe in $ExeFiles) {
                    Copy-Item -LiteralPath $Exe.FullName -Destination (Join-Path $StageRelDir $Exe.Name) -Force
                }
                [System.IO.Directory]::Move($StageRelDir, $ReleaseDir)
                Step "staged immutable release directory $ReleaseDir"
            } catch {
                Remove-Item -LiteralPath $StageRelDir -Recurse -Force -ErrorAction SilentlyContinue
                if (-not (Test-Path -LiteralPath (Join-Path $ReleaseDir 'blaze.exe') -PathType Leaf)) {
                    Fail "could not stage immutable release directory $ReleaseDir." $_.Exception.Message
                }
            }
        }

        foreach ($Exe in $ExeFiles) {
            Step "installing $($Exe.Name) into $BinDir"
            Install-File -SrcFile $Exe.FullName -DestName $Exe.Name
        }
    } elseif ($InstallMode -eq 'archive') {
        foreach ($Exe in $ExeFiles) {
            if ($Exe.Name -iin @('blaze.exe', 'blaze-launcher.exe', 'blaze-fact-shim.exe')) {
                continue
            }
            Step "installing $($Exe.Name) into $BinDir"
            Install-File -SrcFile $Exe.FullName -DestName $Exe.Name
        }
    }

    if ($InstallMode -eq 'archive') {
        $ExploreWasm = Join-Path $SourceDir 'explore-core.wasm'
        if (Test-Path -LiteralPath $ExploreWasm -PathType Leaf) {
            Step 'installing explore-core.wasm'
            Install-File -SrcFile $ExploreWasm -DestName 'explore-core.wasm'
        }

        # Sync bundled content-addressed toolchain shelf for legacy pre-BZEX01 archives.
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
                $TmpEntry = Join-Path $DestToolchain ('.' + [Guid]::NewGuid().ToString('N') + '.blaze-new')
                try {
                    [IO.File]::Copy($Item.FullName, $TmpEntry)
                    try {
                        [IO.File]::Move($TmpEntry, $DestFile)
                        $NewCount++
                    } catch [IO.IOException] {
                        if (-not [IO.File]::Exists($DestFile)) { throw }
                        $KeptCount++
                    }
                } finally {
                    if ([IO.File]::Exists($TmpEntry)) {
                        Remove-Item -LiteralPath $TmpEntry -Force -ErrorAction Continue
                    }
                }
            }
            Step "synced bundled toolchain shelf in $DestToolchain ($NewCount new, $KeptCount already there)"
        }
    }

    # Remove stale default pointer and follow canary channel in config.toml when installed via canary.
    $DefaultLink = Join-Path $BlazeHome 'default'
    if (Test-Path -LiteralPath $DefaultLink) {
        Remove-Item -LiteralPath $DefaultLink -Force -ErrorAction SilentlyContinue
    }
    if ($Channel -eq 'canary' -and -not $Version) {
        $ConfigPath = Join-Path $BlazeHome 'config.toml'
        $ConfigText = if (Test-Path -LiteralPath $ConfigPath -PathType Leaf) {
            Get-Content -LiteralPath $ConfigPath -Raw -Encoding UTF8
        } else {
            ''
        }
        if ($null -eq $ConfigText) {
            $ConfigText = ''
        }
        # Keep each line ending, including in files with mixed CRLF and LF.
        $Lines = [regex]::Split($ConfigText, '(\r?\n)')
        $Newline = if ($Lines.Length -gt 1) { $Lines[1] } else { [Environment]::NewLine }
        $Header = -1
        $InRoot = $true
        $InUpdate = $false
        $Quote = ''
        $Depth = 0
        $ValueStart = -1
        for ($i = 0; $i -lt $Lines.Length; $i += 2) {
            $Line = $Lines[$i]
            if (-not $Quote -and $Depth -eq 0) {
                if ($Line -cmatch '^\s*\[') {
                    $InRoot = $false
                    $InUpdate = $Line -cmatch '^\s*\[\s*update\s*\]\s*(#.*)?$'
                    if ($InUpdate) { $Header = $i }
                    continue
                }
                if (($InRoot -and $Line -cmatch '^\s*update\s*\.\s*channel\s*=\s*') -or
                    ($InUpdate -and $Line -cmatch '^\s*channel\s*=\s*')) {
                    $ValueStart = $i
                    $Prefix = $Matches[0]
                }
            }

            # Only triple quotes span lines. Ignore comments, escapes and brackets in strings.
            for ($j = 0; $j -lt $Line.Length; $j++) {
                $Char = [string]$Line[$j]
                if ($Quote -and $Quote[0] -eq '"' -and $Char -eq '\') {
                    $j++
                } elseif ($Char -eq '"' -or $Char -eq "'") {
                    $Triple = $j + 2 -lt $Line.Length -and $Line.Substring($j, 3) -eq ($Char * 3)
                    if (-not $Quote) {
                        $Quote = $Char
                        if ($Triple) {
                            $Quote = $Char * 3
                            $j += 2
                        }
                    } elseif ($Quote -eq $Char) {
                        $Quote = ''
                    } elseif ($Triple -and $Quote[0] -eq $Char) {
                        # Up to two extra quotes can precede the closing delimiter.
                        $j += 2
                        while ($j + 1 -lt $Line.Length -and $Line[$j + 1] -eq $Char) { $j++ }
                        $Quote = ''
                    }
                } elseif ($Quote) {
                    continue
                } elseif ($Char -eq '#') {
                    break
                } elseif ($Char -eq '[' -or $Char -eq '{') {
                    $Depth++
                } elseif ($Char -eq ']' -or $Char -eq '}') {
                    $Depth--
                }
            }
            if ($ValueStart -ge 0 -and -not $Quote -and $Depth -eq 0) {
                $ValueEnd = $Line.Substring(0, $j).TrimEnd().Length
                $Lines[$ValueStart] = $Prefix + '"canary"' + $Line.Substring($ValueEnd)
                for ($k = $ValueStart + 1; $k -le $i; $k++) { $Lines[$k] = '' }
                break
            }
        }
        if ($Quote -or $Depth -ne 0) {
            Fail "Unterminated TOML value in $ConfigPath."
        }
        if ($ValueStart -lt 0) {
            if ($Header -ge 0) {
                if ($Header + 1 -lt $Lines.Length) { $Newline = $Lines[$Header + 1] }
                $Lines[$Header] += $Newline + 'channel = "canary"'
            } else {
                if ($ConfigText -and -not $ConfigText.EndsWith("`n")) { $Lines[-1] += $Newline }
                if ($ConfigText) { $Lines[-1] += $Newline }
                $Lines[-1] += '[update]' + $Newline + 'channel = "canary"' + $Newline
            }
        }
        $Updated = $Lines -join ''
        if ($Updated -cne $ConfigText) {
            Write-Utf8NoBom -FilePath $ConfigPath -Text $Updated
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
            $env:Path = if ($env:Path) { "$BinDir;$env:Path" } else { $BinDir }
        }
    }

    # Stream pre-indexed BZEX01/BZWC01 std/bstd sysroot into %BLAZE_HOME%\store (matching site/install.sh).
    $BlazeExe = Join-Path $BinDir 'blaze.exe'
    $StoreDir = Join-Path $BlazeHome 'store'
    $HasExistingStore = (Test-Path -LiteralPath $StoreDir -PathType Container) -and
        (@(Get-ChildItem -LiteralPath $StoreDir -Force -ErrorAction SilentlyContinue).Count -gt 0)

    if ($InstallMode -eq 'archive') {
        if ($SkipToolchain) {
            Step 'Rust (the nightly blaze pins) is downloaded at the first build'
        } else {
            Step 'checking toolchain via blaze.exe toolchain'
            $PrevEap = $ErrorActionPreference
            $PrevBlazeHome = $env:BLAZE_HOME
            $ErrorActionPreference = 'Continue'
            try {
                $env:BLAZE_HOME = $BlazeHome
                $TcOut = (& $BlazeExe toolchain 2>&1 | Out-String).Trim()
                $TcCode = $LASTEXITCODE
            } finally {
                $ErrorActionPreference = $PrevEap
                if ($null -eq $PrevBlazeHome) {
                    Remove-Item Env:BLAZE_HOME -ErrorAction SilentlyContinue
                } else {
                    $env:BLAZE_HOME = $PrevBlazeHome
                }
            }
            if ($TcCode -ne 0) {
                Fail 'blaze is installed, but the Rust it builds with could not be prepared; the first build tries again.' $TcOut
            }
            if ($TcOut) {
                Step $TcOut
            }
        }
    } elseif ($SkipToolchain) {
        Step 'BZEX01 sysroot stream skipped (-NoToolchain); run `blaze sysroot fetch` anytime'
    } else {
        Write-Host "Streaming pre-indexed std/bstd sysroot into $StoreDir..."
        $SysrootArgs = @('sysroot', 'fetch')
        if ($Tag -and $ReleaseBaseUrl -and $WantSysrootSha) {
            if (-not (Test-Sha256Hex $WantSysrootSha)) {
                Fail "invalid SHA-256 entry in SHA256SUMS for $SysrootAsset." $WantSysrootSha
            }
            $SysrootUrl = "$ReleaseBaseUrl/$SysrootAsset"
            if ($HasExistingStore -and $null -eq $env:BLAZE_SHARD_UNITS) {
                # Warm store: probe BZEX01 prefix via HTTP Range and fetch ONLY missing BZWC01 segments.
                $SysrootArgs += @('--url', $SysrootUrl)
            } else {
                $SysrootArgs += @('--url', $SysrootUrl, '--sha256', $WantSysrootSha)
            }
        }
        $SysrootReleaseUri = $Releases -as [Uri]
        if (-not $SysrootReleaseUri -or -not $SysrootReleaseUri.IsAbsoluteUri -or $SysrootReleaseUri.Scheme -ne 'https' -or
            -not $SysrootReleaseUri.Host -or $SysrootReleaseUri.Query -or $SysrootReleaseUri.Fragment -or $SysrootReleaseUri.UserInfo) {
            Fail "BLAZE_RELEASES is '$Releases', which is not an https:// address." `
                'A release and its checksums come from there together, so they are fetched over HTTPS only.'
        }
        $PrevEap = $ErrorActionPreference
        $PrevBlazeHome = $env:BLAZE_HOME
        $PrevBlazeReleases = $env:BLAZE_RELEASES
        $ErrorActionPreference = 'Continue'
        try {
            $env:BLAZE_HOME = $BlazeHome
            $env:BLAZE_RELEASES = $Releases
            $SysrootOut = (& $BlazeExe @SysrootArgs 2>&1 | Out-String).Trim()
            $SysrootCode = $LASTEXITCODE
        } finally {
            $ErrorActionPreference = $PrevEap
            if ($null -eq $PrevBlazeHome) {
                Remove-Item Env:BLAZE_HOME -ErrorAction SilentlyContinue
            } else {
                $env:BLAZE_HOME = $PrevBlazeHome
            }
            if ($null -eq $PrevBlazeReleases) {
                Remove-Item Env:BLAZE_RELEASES -ErrorAction SilentlyContinue
            } else {
                $env:BLAZE_RELEASES = $PrevBlazeReleases
            }
        }
        if ($SysrootCode -ne 0) {
            Fail 'blaze is installed, but streaming the verified BZEX01 sysroot bundle failed; run `blaze sysroot fetch` to retry.' $SysrootOut
        }
        if ($SysrootOut) {
            Step $SysrootOut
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
