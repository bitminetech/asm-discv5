import ImportedProofs.Discv5ENRDecode.X86WordMatch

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

def byteString (xs : List UInt8) : ByteArray := ⟨xs.toArray⟩

theorem string_eq {bs : ByteArray} {xs : List UInt8} :
    bs = byteString xs ↔ bs.data.toList = xs := by
  constructor
  · rintro rfl; simp [byteString]
  · intro h
    apply ByteArray.ext
    exact Array.toList_inj.mp (by simpa [byteString] using h)

theorem four_match (width : key.length = 4) (fit : key.offset + key.length ≤ wire.size) :
    matchesName .d (Value.trunc .d (wireBits wire key.offset 4)) 16 = true ↔
      wireRowBytes wire key = byteString [0x75, 0x64, 0x70, 0x36] := by
  rw [matches_dword, string_eq, ← row_bytes fit]
  have low (x : Val) : (Value.trunc .d x).setWidth 32 = x.setWidth 32 := by
    rw [Value.trunc, BitVec.setWidth_and]
    exact BitVec.and_allOnes
  rw [low, rowBytes, width]
  exact packed_iff (xs := [wire.data[key.offset]!, wire.data[key.offset+1]!,
    wire.data[key.offset+2]!, wire.data[key.offset+3]!])
    (ys := [0x75,0x64,0x70,0x36]) (w := 32) rfl (by simp) (by simp)

def secpPrefix : List UInt8 := [0x73,0x65,0x63,0x70,0x32,0x35,0x36,0x6b]

theorem eight_match (wire : ByteArray) (i : Nat) :
    matchesName .q (wireBits wire i 8) 24 = true ↔
      ((List.range 8).map fun j => wire.data[i+j]!) = secpPrefix := by
  rw [matches_qword]
  exact packed_iff (xs := [wire.data[i+0]!, wire.data[i+1]!, wire.data[i+2]!, wire.data[i+3]!, wire.data[i+4]!, wire.data[i+5]!, wire.data[i+6]!, wire.data[i+7]!])
    (ys := secpPrefix) (w := 64) rfl (by simp) (by simp)

def octetValue (b : UInt8) : Val := Value.trunc .d (Value.zext .b (b.toBitVec.setWidth 64))

theorem ninth_match (b : UInt8) : matchesName .b (octetValue b) 32 = true ↔ b = 0x31 := by
  have check : ∀ b : BitVec 8, matchesName .b (octetValue (UInt8.ofBitVec b)) 32 = true ↔
      UInt8.ofBitVec b = 0x31 := by decide +kernel
  exact check b.toBitVec

theorem nine_match (width : key.length = 9) (fit : key.offset + key.length ≤ wire.size) :
    (matchesName .q (wireBits wire key.offset 8) 24 = true ∧
      matchesName .b (octetValue wire.data[key.offset+8]!) 32 = true) ↔
      wireRowBytes wire key = byteString (secpPrefix ++ [0x31]) := by
  rw [eight_match, ninth_match, string_eq, ← row_bytes fit, rowBytes, width]
  simp [List.range_succ, secpPrefix, and_assoc]

end Discv5.ENRDecode.X86_64
