# irm https://ix.dev/blaze/install.ps1 | iex
Write-Host 'blaze has no Windows release yet. Progress: https://github.com/indexable-inc/blaze/issues/1389' -ForegroundColor Yellow
Write-Host 'In WSL 2 on ARM64, the Linux build works: curl -fsSL https://ix.dev/blaze | sh'
throw 'blaze was not installed.'
