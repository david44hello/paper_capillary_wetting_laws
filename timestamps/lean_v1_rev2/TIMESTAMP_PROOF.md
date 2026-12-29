# Cryptographic Timestamp Proof — paper_capillary_wetting_laws (lean_v1_rev2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_capillary_wetting_laws (lean_v1_rev2)`
- **Proof Package Generated:** `2026-12-29 05:14:15 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `f6a78888001bfff7903fdba5d34526e2ed551abcbacbc7d8c72815ad114346ee`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-29 05:14:13 UTC** (signed by DigiCert, serial `0xD80D33BFC0DC247C72B6E9AB44CC7F34`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-29 05:14 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `lean/.gitignore` | 7 | `fde850d24186b6e99c8c0debd641fb3ab85198b109eb66f71a1fea02bd6ea1b3` |
| `lean/CLAIM_MAP.tsv` | 29,832 | `54173b0def17ba8b7c137b4e41c5e701252f7c0c07a601f1685221d22d8ecc9e` |
| `lean/CapillaryWetting/Defs.lean` | 48,172 | `71ef2652f118a53edcf1cbb0873e2d8dedb45ec2927a377680cf4072ce2f7d5e` |
| `lean/CapillaryWetting/Paper/Statements.lean` | 71,100 | `85fe676d908071d4ff3e6d7bd334ce3ddb72cd015a30b76ac16c87e115e39ad9` |
| `lean/CapillaryWetting/Proofs/BarrierReduction.lean` | 62,051 | `019eccf17897e0b633a83469b5bb1a007d72274d7a8eb812c243191290bf07d4` |
| `lean/CapillaryWetting/Proofs/BridgePinning.lean` | 124,524 | `fc1d2612d2291b49e55d3887cf35ed73d20a9e993a2dc2443fe7a9459fd2b81f` |
| `lean/CapillaryWetting/Proofs/OmniphobicOverhang.lean` | 83,552 | `773f548ea8d189e061d8fb5637eea8f22260b5f6efa4404745b6f1fb91b06f2d` |
| `lean/CapillaryWetting/Proofs/PendantDuality.lean` | 80,137 | `96f54ce3c860161973ab8205b5e0a0d21b757b7d752eeefe94ce6d7255a20057` |
| `lean/CapillaryWetting/Proofs/SessileEquipartition.lean` | 123,882 | `5ed17cce614465691c5560f120e3b0541bac0d8faad7527e45e797bc44314119` |
| `lean/CapillaryWetting/Witnesses.lean` | 78,442 | `22feba1800f50c59ee179cca6cc4c0257f5f6c9e89495593478c2282effba26b` |
| `lean/CapillaryWetting.lean` | 460 | `07798a27a92e0a3c97c8a85e10c706b9e06b8ca8ccb1173f2d07eaaffa8e9ea7` |
| `lean/PrintAxioms.lean` | 8,797 | `56ef41c5cc1f8958524f83e8b80c7fc95158157d1dca6b659a9b971f9e7cac26` |
| `lean/README.md` | 20,672 | `12a5f750570e90d8e47eb67f608935f73bb7788dd8a93289e0530595d4c13777` |
| `lean/RegistryChallenge.lean` | 113,506 | `d21b4f323e3ea18b7e6fd76cf65aa00e6f67f7f862aa7ac9fd9dfcd6a92797fb` |
| `lean/RegistrySolution.lean` | 243 | `18cf5d9fdd72a187d64ab5e72aa99e482e7bbda7622401ac0d1181749c877f45` |
| `lean/WHAT_TO_READ.md` | 17,818 | `3de7e16b829ed56a5402589add69ad5e628ed7fc661269b82cdaab458c90505f` |
| `lean/comparator.json` | 4,218 | `e83298a180714d19772d02e473cbcb89647e6ba066d20be420c4034450d63508` |
| `lean/lake-manifest.json` | 3,135 | `3106951d28bbd253a253de443863d86e96a2bf69c2c4c673396e4523302eb169` |
| `lean/lakefile.toml` | 417 | `3fb5a7b08eef5c377e997ce0ec48bf2f262f62bc851c9bd96d442026188d3d3f` |
| `lean/lean-toolchain` | 25 | `8fb7c58358b1b6d48fcc33c9b1346e0b3e1e0fca517e1e3c0f8d36860b75c205` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `f6a78888001bfff7903fdba5d34526e2ed551abcbacbc7d8c72815ad114346ee`) at **`2026-12-29 05:14:13 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `f6a78888001bfff7903fdba5d34526e2ed551abcbacbc7d8c72815ad114346ee`) — **Pending Bitcoin confirmation — submitted 2026-12-29 05:14 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
