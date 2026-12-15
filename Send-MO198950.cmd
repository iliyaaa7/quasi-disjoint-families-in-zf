@echo off
setlocal
cd /d "%~dp0"
echo Send the two public MO-198950 Lean files to LeftToSolve as iliyaaa7 under Apache 2.0.
echo The SSH private key stays on this computer. OpenSSH may prompt for its passphrase.
choice /C YN /M "Sign and submit"
if errorlevel 2 exit /b
where ssh-keygen >nul 2>&1
if errorlevel 1 (
 echo Install the OpenSSH Client from Windows Optional Features first.
 pause
 exit /b 1
)
where py >nul 2>&1
if errorlevel 1 (
 python -I submit198950.py --send
) else (
 py -3 -I submit198950.py --send
)
pause
