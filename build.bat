@echo off
cd /d "%~dp0"
if not exist issuer_nemesis.pub (
  echo issuer_nemesis.pub is not in this folder. Copy it here first ^(the word issuer makes it^).
  pause
  exit /b 1
)
python -m PyInstaller --clean --noconfirm nemesis.spec
if errorlevel 1 (
  echo The build failed.
  pause
  exit /b 1
)
echo Done: dist\clossys4.3.5.exe. Copy it into your own folder and into the guests' folders.
pause
