import ImportedProofs.Secp256k1Decompress.ARM64.LiftReturn
import ImportedProofs.Secp256k1Decompress.Reference

namespace Discv5.Imported.Secp256k1Decompress.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.P256.PointLoad (read_be_limbs_on)
open Crypto.Kzg.FrFromDigest (digest_words_value digestValue digestAt)
open Secp256k1LiftX.ARM64 (originalTag originalX)

def inputTag (s : State) : Nat := (s.mem.read8 (s.readReg64 .x0)).toNat

def inputX (s : State) : Nat :=
  readCoordinate (AES128GHASH.RV64.octets s.mem (s.readReg64 .x0 + 1#64) 32)

theorem Entry.liftTag {s : State} (h : Entry s) :
    (originalTag (liftState s)).toNat = inputTag s := by
  unfold originalTag inputTag
  rw [h.liftRegisters.input]
  have inside : (input s).Contains (s.readReg64 .x0) := by
    simpa only [input, BitVec.add_zero] using
      caller_region_contains_offset (input s) h.inputGrant.valid 0 (by change 0 < 33; decide)
  have same := h.liftMemoryOutsideStack (s.readReg64 .x0) (fun hs => h.stackInput _ ⟨hs, inside⟩)
  unfold Arm64.Memory.read8
  rw [same]

theorem Entry.liftCoordinate {s : State} (h : Entry s) :
    originalX (liftState s) = inputX s := by
  have same p (hp : (input s).Contains p) : (liftState s).mem.cells p = s.mem.cells p :=
    h.liftMemoryOutsideStack p (fun hs => h.stackInput p ⟨hs, hp⟩)
  have limb := read_be_limbs_on h.inputGrant.valid same 1 (by change 1 + 32 ≤ 33; decide)
  unfold originalX inputX
  rw [h.liftRegisters.input]
  change (Crypto.Kzg.FrFromDigest.digestWords _ ((input s).base + BitVec.ofNat 64 1)).value = _
  rw [limb, digest_words_value]
  simp only [digestValue, digestAt, Vector.toList_mk, EthLib.Base.ByteOrder.ofBE_eq_foldl,
    readCoordinate]
  rfl

end Discv5.Imported.Secp256k1Decompress.ARM64
