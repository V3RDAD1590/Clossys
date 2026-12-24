# Clossys
This will be a big upgrade of the previous 4.3.3 version made by H4xx0rz & N3uro

[![DOI](https://zenodo.org/badge/github/1500108089.svg)](https://doi.org/10.5281/zenodo.25584902)

Clossys4.3.3 in the past running  AF_INET IPV9_INET as a kernel module. (2017):
<a href="https://github.com/user-attachments/assets/1dbce966-960d-4d4c-9ef7-42db8c7a8222" />1dbce966-960d-4d4c-9ef7-42db8c7a8222.jpg</a>

Clossys4.3.5.exe only working version; currently running on windows (linux compatible): 
<img width="1098" height="620" alt="image" src="https://github.com/user-attachments/assets/55e4da88-d9dc-4c34-81b4-f2f5d501ea2f" />


<img width="4939" height="1891" alt="image" src="https://github.com/user-attachments/assets/7d236acf-81f7-49b1-8573-38dcedcd918f" />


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

Unaudited demo - true build is several versions ahead. for my privacy purposes.
Do not rely on it for protection.

Licence of the code: PolyForm Noncommercial 1.0.0, see `LICENSE`.
