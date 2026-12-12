@echo off
setlocal
set "ROOT=%~dp0"
pushd "%ROOT%" >nul || exit /b 1

if not exist "target\bootstrap" mkdir "target\bootstrap"

set "CC_BIN=%CC%"
if "%CC_BIN%"=="" (
    where clang >nul 2>&1 && set "CC_BIN=clang"
)
if "%CC_BIN%"=="" (
    where gcc >nul 2>&1 && set "CC_BIN=gcc"
)
if "%CC_BIN%"=="" (
    where cl >nul 2>&1 && set "CC_BIN=cl"
)
if "%CC_BIN%"=="" (
    echo error: no C compiler found ^(tried clang, gcc, cl^); set CC=^<compiler^> >&2
    popd >nul
    exit /b 1
)

set "SOURCE_DATE_EPOCH=0"
set "IS_CL=0"
for %%C in ("%CC_BIN%") do (
    if /i "%%~nxC"=="cl" set "IS_CL=1"
    if /i "%%~nxC"=="cl.exe" set "IS_CL=1"
)
if "%IS_CL%"=="1" (
    "%CC_BIN%" /nologo /TC /O2 /Fe:target\bootstrap\driver.exe /Fo:target\bootstrap\ tools\mblaze\bootstrap.c || (popd >nul & exit /b 1)
) else (
    "%CC_BIN%" -std=c99 -O2 tools\mblaze\bootstrap.c -o target\bootstrap\driver.exe || (popd >nul & exit /b 1)
)

"target\bootstrap\driver.exe" %*
set "RC=%ERRORLEVEL%"
popd >nul
exit /b %RC%
