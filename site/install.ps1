#Requires -Version 5.1
<#
.SYNOPSIS
    Installs experimental Windows builds of blaze (v0.2, x86_64-pc-windows-msvc).

.DESCRIPTION
    Downloads the experimental Windows release archive from GitHub Releases
    (indexable-inc/blaze), verifies its SHA-256 checksum, installs blaze.exe and
    blaze-launcher.exe into $env:BLAZE_HOME\bin (default: $env:USERPROFILE\.blaze\bin),
    and adds that folder to the current user's PATH.

    Usage:
      irm https://ix.dev/blaze/install.ps1 | iex
      & ([scriptblock]::Create((irm https://ix.dev/blaze/install.ps1))) -Channel canary
      & ([scriptblock]::Create((irm https://ix.dev/blaze/install.ps1))) -Version 0.2.0

.NOTES
    Windows support is EXPERIMENTAL in v0.2.
    Please report issues and feedback on:
      - GitHub:  https://github.com/indexable-inc/blaze/issues/1389
      - Discord: https://discord.gg/KWnzdyJpZ3
      - X:       @andrewgazelka (https://x.com/andrewgazelka)
      - Email:   andrew@ix.dev
#>
[CmdletBinding()]
param(
    [string]$Version = $env:BLAZE_VERSION,
    [string]$Channel = $env:BLAZE_CHANNEL,
    [switch]$NoToolchain,
    [switch]$NoPathUpdate
)

$ErrorActionPreference = 'Stop'
Set-StrictMode -Version Latest

if ([Net.ServicePointManager]::SecurityProtocol -band [Net.SecurityProtocolType]::Tls12) {
    # TLS 1.2 already enabled.
} else {
    [Net.ServicePointManager]::SecurityProtocol = [Net.ServicePointManager]::SecurityProtocol -bor [Net.SecurityProtocolType]::Tls12
}

$Repo = if ($env:BLAZE_REPO) { $env:BLAZE_REPO } else { 'indexable-inc/blaze' }
$ArchiveOverride = $env:BLAZE_ARCHIVE
$SkipToolchain = $NoToolchain.IsPresent -or ($env:BLAZE_NO_TOOLCHAIN -eq '1')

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
    Write-Host "  $Msg" -ForegroundColor DarkGray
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
    Fail "blaze has no channel '$Channel'." 'Supported channels are stable (default) and canary.'
}

# Detect host architecture.
$Arch = $env:PROCESSOR_ARCHITECTURE
if ($env:PROCESSOR_ARCHITEW6432) {
    $Arch = $env:PROCESSOR_ARCHITEW6432
}
switch ($Arch.ToUpperInvariant()) {
    'AMD64' {
        $Target = 'x86_64-pc-windows-msvc'
        $Machine = 'Windows on x86-64 (experimental v0.2)'
    }
    default {
        Fail "blaze has no experimental Windows build for architecture '$Arch' yet." `
            "Currently experimental Windows builds target x86_64-pc-windows-msvc.`nTrack progress on https://github.com/indexable-inc/blaze/issues/1389 or https://discord.gg/KWnzdyJpZ3."
    }
}

Write-Host ''
Write-Host 'note: Windows support is EXPERIMENTAL in Blaze v0.2.' -ForegroundColor Yellow
Write-Host '      Please report issues & feedback: https://discord.gg/KWnzdyJpZ3 | #1389 | @andrewgazelka | andrew@ix.dev' -ForegroundColor Yellow
Write-Host ''

# Create isolated temp directory.
$TempDir = Join-Path ([System.IO.Path]::GetTempPath()) ("blaze-install-" + [System.Guid]::NewGuid().ToString('N'))
New-Item -ItemType Directory -Path $TempDir -Force | Out-Null

try {
    $Tag = ''
    $AssetPath = ''

    if ($ArchiveOverride) {
        if (-not (Test-Path -LiteralPath $ArchiveOverride -PathType Leaf)) {
            Fail "BLAZE_ARCHIVE file does not exist: $ArchiveOverride"
        }
        $AssetName = Split-Path -Leaf $ArchiveOverride
        Write-Host "Installing blaze from $AssetName for $Machine..."
        $AssetPath = Join-Path $TempDir $AssetName
        Copy-Item -LiteralPath $ArchiveOverride -Destination $AssetPath -Force
    } else {
        $Headers = @{ 'User-Agent' = 'blaze-install-ps1' }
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
                Fail "could not query GitHub releases for $Repo." "$($_.Exception.Message)`nURL: $ApiUrl"
            }
            if ($Channel -eq 'canary') {
                $Picked = $Resp | Where-Object { $_.tag_name -ne 'channels' -and -not $_.draft } | Select-Object -First 1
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
        $AssetUrl = "$BaseUrl/$AssetName"
        $ShaUrl = "$BaseUrl/$ShaName"

        Write-Host "Installing blaze $($Tag.TrimStart('v')) for $Machine..."
        Step "downloading checksum $ShaUrl"
        $ShaPath = Join-Path $TempDir $ShaName
        try {
            Invoke-WebRequest -Uri $ShaUrl -OutFile $ShaPath -Headers $Headers -UseBasicParsing -TimeoutSec 60
        } catch {
            Fail "blaze release $Tag has no experimental Windows build ($AssetName) yet." `
                "Check https://github.com/$Repo/releases/tag/$Tag or follow https://github.com/$Repo/issues/1389."
        }

        $ShaText = (Get-Content -LiteralPath $ShaPath -Raw).Trim()
        if ($ShaText -match '^([0-9a-fA-F]{64})\b') {
            $WantHash = $Matches[1].ToLowerInvariant()
        } else {
            Fail "unexpected SHA-256 file format in $ShaName." $ShaText
        }

        Step "downloading archive $AssetUrl"
        $AssetPath = Join-Path $TempDir $AssetName
        try {
            Invoke-WebRequest -Uri $AssetUrl -OutFile $AssetPath -Headers $Headers -UseBasicParsing -TimeoutSec 300
        } catch {
            Fail "downloading $AssetName failed." "$($_.Exception.Message)`nURL: $AssetUrl"
        }

        Step 'verifying SHA-256 checksum'
        $GotHash = (Get-FileHash -LiteralPath $AssetPath -Algorithm SHA256).Hash.ToLowerInvariant()
        if ($GotHash -ne $WantHash) {
            Fail 'downloaded archive checksum does not match published SHA-256; aborting installation.' `
                "$AssetName`: got $GotHash, expected $WantHash"
        }
    }

    # Unpack archive.
    $UnpackDir = Join-Path $TempDir 'unpacked'
    New-Item -ItemType Directory -Path $UnpackDir -Force | Out-Null
    Step 'extracting archive'
    Expand-Archive -LiteralPath $AssetPath -DestinationPath $UnpackDir -Force

    # Locate folder containing blaze.exe (either top-level or single nested release folder).
    $SourceDir = $UnpackDir
    if (-not (Test-Path -LiteralPath (Join-Path $SourceDir 'blaze.exe') -PathType Leaf)) {
        $SubDirs = @(Get-ChildItem -LiteralPath $UnpackDir -Directory)
        if ($SubDirs.Count -eq 1 -and (Test-Path -LiteralPath (Join-Path $SubDirs[0].FullName 'blaze.exe') -PathType Leaf)) {
            $SourceDir = $SubDirs[0].FullName
        } else {
            Fail 'archive does not contain blaze.exe.' "Check https://github.com/$Repo/releases."
        }
    }

    # Determine BLAZE_HOME (%BLAZE_HOME%, else %USERPROFILE%\.blaze, else %LOCALAPPDATA%\blaze).
    if ($env:BLAZE_HOME) {
        $BlazeHome = $env:BLAZE_HOME
    } elseif ($env:USERPROFILE) {
        $BlazeHome = Join-Path $env:USERPROFILE '.blaze'
    } elseif ($env:LOCALAPPDATA) {
        $BlazeHome = Join-Path $env:LOCALAPPDATA 'blaze'
    } else {
        Fail 'could not determine installation directory: BLAZE_HOME, USERPROFILE, and LOCALAPPDATA are all unset.'
    }

    $BinDir = Join-Path $BlazeHome 'bin'
    New-Item -ItemType Directory -Path $BinDir -Force | Out-Null

    function Install-Binary([string]$SrcFile, [string]$DestName) {
        $DestPath = Join-Path $BinDir $DestName
        $StagingPath = Join-Path $BinDir (".$DestName.blaze-new")
        Copy-Item -LiteralPath $SrcFile -Destination $StagingPath -Force
        if (Test-Path -LiteralPath $DestPath) {
            # Windows cannot overwrite a running executable directly; move the old one aside first.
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

    foreach ($BinName in @('blaze.exe', 'blaze-launcher.exe', 'blaze-fact-shim.exe')) {
        $Src = Join-Path $SourceDir $BinName
        if (Test-Path -LiteralPath $Src -PathType Leaf) {
            Step "installing $BinName into $BinDir"
            Install-Binary -SrcFile $Src -DestName $BinName
        } elseif ($BinName -eq 'blaze.exe') {
            Fail "archive is missing required binary $BinName."
        }
    }

    # Copy bundled toolchain shelf if included.
    $SrcToolchain = Join-Path $SourceDir 'toolchain'
    if (Test-Path -LiteralPath $SrcToolchain -PathType Container) {
        $DestToolchain = Join-Path $BlazeHome 'toolchain'
        New-Item -ItemType Directory -Path $DestToolchain -Force | Out-Null
        foreach ($Item in Get-ChildItem -LiteralPath $SrcToolchain -File) {
            $DestFile = Join-Path $DestToolchain $Item.Name
            if (-not (Test-Path -LiteralPath $DestFile -PathType Leaf)) {
                Copy-Item -LiteralPath $Item.FullName -Destination $DestFile -Force
            }
        }
        Step "synced bundled toolchain shelf into $DestToolchain"
    }

    # Update user PATH idempotently.
    $PathUpdated = $false
    if (-not $NoPathUpdate.IsPresent) {
        $UserPath = [Environment]::GetEnvironmentVariable('Path', 'User')
        $Entries = @()
        if ($UserPath) {
            $Entries = $UserPath -split ';' | Where-Object { $_ -ne '' }
        }
        $NormalizedBin = $BinDir.TrimEnd('\')
        $AlreadyInUserPath = $Entries | Where-Object { $_.TrimEnd('\') -ieq $NormalizedBin }
        if (-not $AlreadyInUserPath) {
            $NewUserPath = if ($Entries.Count -gt 0) { "$BinDir;$($Entries -join ';')" } else { $BinDir }
            [Environment]::SetEnvironmentVariable('Path', $NewUserPath, 'User')
            $PathUpdated = $true
        }
        $ProcEntries = ($env:Path -split ';') | Where-Object { $_ -ne '' }
        if (-not ($ProcEntries | Where-Object { $_.TrimEnd('\') -ieq $NormalizedBin })) {
            $env:Path = "$BinDir;$env:Path"
        }
    }

    $BlazeExe = Join-Path $BinDir 'blaze.exe'
    if (-not $SkipToolchain) {
        Step 'verifying installed blaze.exe --version'
        & $BlazeExe --version
    }

    Write-Host ''
    Write-Host "blaze is installed at $BlazeExe" -ForegroundColor Green
    if ($PathUpdated) {
        Write-Host "Added $BinDir to your user PATH. Open a new terminal for PATH changes to apply everywhere."
    }
    Write-Host ''
    Write-Host 'Experimental Windows v0.2 notes:' -ForegroundColor Yellow
    Write-Host '  - Windows support is experimental and community-tested.'
    Write-Host '  - Unsupported subsystems (e.g. Windows sandbox / JIT launcher / PE AOT) fail loudly rather than silently.'
    Write-Host '  - Please share test results and bug reports:'
    Write-Host '      GitHub:  https://github.com/indexable-inc/blaze/issues/1389'
    Write-Host '      Discord: https://discord.gg/KWnzdyJpZ3'
    Write-Host '      X:       @andrewgazelka (https://x.com/andrewgazelka)'
    Write-Host '      Email:   andrew@ix.dev'
    Write-Host ''
    Write-Host 'Try it in a Rust project:'
    Write-Host '    blaze check'
} finally {
    if (Test-Path -LiteralPath $TempDir) {
        Remove-Item -LiteralPath $TempDir -Recurse -Force -ErrorAction SilentlyContinue
    }
}
