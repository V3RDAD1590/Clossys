import os

here = SPECPATH
key = os.path.join(here, 'issuer_nemesis.pub')
icon = os.path.join(here, 'ipv9.ico')
if os.path.isfile(key):
    print('ISNP: issuer_nemesis.pub goes into the exe')
else:
    print('ISNP: NO issuer_nemesis.pub beside nemesis.spec: this exe will say "no issuer key"')

a = Analysis(
    [os.path.join(here, 'clossys.py')],
    pathex=[],
    binaries=[],
    datas=[(key, '.')] if os.path.isfile(key) else [],
    hiddenimports=[],
    hookspath=[],
    hooksconfig={},
    runtime_hooks=[],
    excludes=[],
    noarchive=False,
    optimize=0,
)
pyz = PYZ(a.pure)

exe = EXE(
    pyz,
    a.scripts,
    a.binaries,
    a.datas,
    [],
    name='clossys4.3.5',
    debug=False,
    bootloader_ignore_signals=False,
    strip=False,
    upx=True,
    upx_exclude=[],
    runtime_tmpdir=None,
    console=True,
    disable_windowed_traceback=False,
    argv_emulation=False,
    target_arch=None,
    codesign_identity=None,
    entitlements_file=None,
    icon=[icon] if os.path.isfile(icon) else None,
)
