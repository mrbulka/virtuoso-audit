{
  nixConfig = {
    extra-substituters = [ "https://hacl.cachix.org" ];
    extra-trusted-public-keys = [
      "hacl.cachix.org-1:FzsZ2xsByOwKwIWNPII7yMOelJNDZ12mDAj3d1eGX0c="
    ];
  };

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
    rust-overlay.url = "github:oxalica/rust-overlay";
    aeneas.url = "github:AeneasVerif/aeneas/0a8562fa5bf989a4ecfd7d89af51f6b70509142b";
  };

  outputs = { self, nixpkgs, rust-overlay, aeneas }:
    let
      system = "x86_64-linux";
      pkgs = import nixpkgs {
        inherit system;
        overlays = [ (import rust-overlay) ];
      };
      rust = pkgs.rust-bin.stable.latest.minimal.override {
        extensions = [ "clippy" "rustfmt" ];
        targets = [ "x86_64-unknown-linux-musl" "wasm32-unknown-unknown" ];
      };
      muslCc = pkgs.pkgsCross.musl64.stdenv.cc;
      lean4_36 = pkgs.stdenv.mkDerivation {
        pname = "lean4";
        version = "4.36.0";
        src = pkgs.fetchurl {
          url = "https://github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-linux.tar.zst";
          sha256 = "1sx6vsr6ljgbffn0q9n0r7dn802i7f1484zlzamydlljignv2yib";
        };
        nativeBuildInputs = [ pkgs.autoPatchelfHook pkgs.zstd ];
        buildInputs = [ pkgs.stdenv.cc.cc.lib pkgs.zlib pkgs.gmp ];
        autoPatchelfIgnoreMissingDeps = [ "libtinfo.so.5" "libncurses.so.5" ];
        unpackPhase = ''
          tar --use-compress-program=unzstd -xf $src
          cd lean-4.36.0-linux
        '';
        installPhase = ''
          mkdir -p $out
          cp -r . $out/
        '';
      };
    in {
      devShells.${system} = {
        default = pkgs.mkShell {
          packages = [
            rust
            muslCc
            pkgs.pkg-config
            pkgs.git
            pkgs.rsync
            pkgs.jq
            pkgs.python3
            pkgs.wabt
          ];
          CARGO_TARGET_X86_64_UNKNOWN_LINUX_MUSL_LINKER = "x86_64-unknown-linux-musl-cc";
          CC_x86_64_unknown_linux_musl = "x86_64-unknown-linux-musl-cc";
          AR_x86_64_unknown_linux_musl = "x86_64-unknown-linux-musl-ar";
        };

        verify = pkgs.mkShell {
          packages = [
            aeneas.packages.${system}.aeneas
            aeneas.packages.${system}.charon
            aeneas.inputs.charon.packages.${system}.rustToolchain
            lean4_36
            pkgs.git
            pkgs.curl
            pkgs.jq
            pkgs.python3
            pkgs.gnutar
            pkgs.zstd
            pkgs.patchelf
          ];
        };
      };
    };
}
