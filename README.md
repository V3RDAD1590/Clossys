# Clossys 4.5.3

Closed shell system. A private network: you enter with an invite.

The commands are in `clossys4.5.3使用手册.txt`.

## The CLOS licence

The only true CLOS licence is the one signed by the key in `issuer_nemesis.pub`. A build carrying any other key is not Nemesis. Forks must use their own plate and name.

The exe says `ISNP: CLOS signed` when it meets the true gateway. To check a release, put the zip and its `.serie` in one folder and run:

    clossys4.3.5.exe --verify PATH

Compare `issuer_nemesis.pub` with a copy published elsewhere first: a false build would vouch for itself.

## From source

Python 3 on Windows:

    pip install -U mpmath cryptography liboqs-python==0.17.0 pyinstaller
    build.bat

No tables are included. A guest gets four from the owner of a gateway.

## Troubleshooting: liboqs

`TAG_MISSING Classic-McEliece-6688128f` means liboqs was built without it. Build it again (cmd.exe, with cmake, ninja and a C compiler):

    git clone --depth 1 --branch 0.17.0 https://github.com/open-quantum-safe/liboqs
    cd liboqs
    cmake -GNinja -S . -B build -DBUILD_SHARED_LIBS=ON -DOQS_BUILD_ONLY_LIB=ON -DOQS_USE_OPENSSL=OFF -DOQS_DIST_BUILD=ON -DOQS_ENABLE_KEM_CLASSIC_MCELIECE=ON -DOQS_MINIMAL_BUILD="KEM_hqc_5;KEM_classic_mceliece_6688128f;KEM_ml_kem_1024" -DCMAKE_BUILD_TYPE=Release
    ninja -C build

Put `build\bin\liboqs.dll` into `oqs\bin\` beside the program.

## Status

Unaudited. Do not rely on it for protection.

Licence of the code: PolyForm Noncommercial 1.0.0, see `LICENSE`.

V3RDAD
