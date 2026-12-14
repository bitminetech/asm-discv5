import ImportedProofs.Discv5ENRDecode.X86TripleOps

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Rlp.Reference (Record)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000


variable {key value : Record}

open Portable (wireRowBytes)

theorem three_bits (wire : ByteArray) (i : Nat) :
    (thirdWord wire i).setWidth 32 =
      (packed [wire.data[i]!,wire.data[i+1]!,wire.data[i+2]!]).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 29 ∨ j = 30 ∨ j = 31 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [thirdWord, combineThird, halfValue, shiftThird, octetValue, Value.trunc, Value.zext,
      Size.mask, wireHalf, packed]

theorem udp_match (width : key.length = 3) (fit : key.offset + key.length ≤ wire.size) :
    matchesName .d (thirdWord wire key.offset) 8 = true ↔
      wireRowBytes wire key = byteString [0x75,0x64,0x70] := by
  rw [matches_dword, three_bits, string_eq, ← row_bytes fit, rowBytes, width]
  exact packed_iff (xs := [wire.data[key.offset]!, wire.data[key.offset+1]!, wire.data[key.offset+2]!])
    (ys := [0x75,0x64,0x70]) (w := 32) rfl (by simp) (by simp)

theorem ip6_match (width : key.length = 3) (fit : key.offset + key.length ≤ wire.size) :
    matchesName .d (thirdWord wire key.offset) 12 = true ↔
      wireRowBytes wire key = byteString [0x69,0x70,0x36] := by
  rw [matches_dword, three_bits, string_eq, ← row_bytes fit, rowBytes, width]
  exact packed_iff (xs := [wire.data[key.offset]!, wire.data[key.offset+1]!, wire.data[key.offset+2]!])
    (ys := [0x69,0x70,0x36]) (w := 32) rfl (by simp) (by simp)

end Discv5.ENRDecode.X86_64
