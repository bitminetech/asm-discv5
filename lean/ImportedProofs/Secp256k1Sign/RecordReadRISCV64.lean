import ImportedProofs.Secp256k1Sign.RecordPart
import ImportedProofs.Secp256k1Sign.RecordFieldRISCV64

namespace Discv5.RecordBuild.RISCV64
open Discv5.RLPBytes.RISCV64
open AES128GHASH.RV64 (octets)
open Discv5.Copy.RISCV64 (Placement codeView)

set_option maxRecDepth 24000
set_option maxHeartbeats 1500000

theorem octets_read (p : Placement) (s : Machine) (m : Arm64.Memory) (a : BitVec 64) (n : Nat)
    (same : ∀ j < n, (codeView p s).byteAt (a + BitVec.ofNat 64 j) = m.read8 (a + BitVec.ofNat 64 j)) :
    readBytes p s a n = (octets m a n).map UInt8.toBitVec := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [readBytes,octets_cons,List.map_cons]
    have first := same 0 (by omega)
    simp only [BitVec.add_zero] at first
    rw [first,ih]
    · rfl
    intro j lt
    have step := same (j+1) (by omega)
    rw [BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 j), ← BitVec.add_assoc] at step
    exact step

variable {s : Machine} {base : BitVec 64} {x : Input} {sk : Vector UInt8 32}
  {i : Nat} {e : EntrySet.Entry} {p : Placement} {m : Arm64.Memory} {pc : BitVec 64}

theorem part_bytes (part : Part) (state : StateInput m base x sk) (it : Iteration x i e)
    (ptr : source s = part.dataAddress (location base i))
    (size : (inputValue s).toNat = (m.read8 (part.sizeAddress (location base i))).toNat)
    (view : ∀ j < (part.contents e).length, (codeView p s).byteAt (part.dataAddress (location base i) + BitVec.ofNat 64 j) =
      m.read8 (part.dataAddress (location base i) + BitVec.ofNat 64 j))
    : dataBytes p s = (part.contents e).map UInt8.toBitVec := by
  obtain ⟨width,contents⟩ := state.part it part
  rw [dataBytes,ptr,size,width,octets_read p s m _ _ view,contents]

theorem encode_part (part : Part) (state : StateInput m base x sk) (it : Iteration x i e)
    (ptr : source s = part.dataAddress (location base i))
    (size : (inputValue s).toNat = (m.read8 (part.sizeAddress (location base i))).toNat)
    (view : ∀ j < (part.contents e).length, (codeView p s).byteAt (part.dataAddress (location base i) + BitVec.ofNat 64 j) =
      m.read8 (part.dataAddress (location base i) + BitVec.ofNat 64 j))
    (grant : Entry p s pc) :
    ∃ u trace, EncodedField p pc (part.contents e) s u trace := by
  have fits := (it.part part).1
  exact encode_field grant (part_bytes part state it ptr size view) (by omega)

end Discv5.RecordBuild.RISCV64
