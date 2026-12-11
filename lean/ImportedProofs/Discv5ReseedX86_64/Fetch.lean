import ImportedProofs.Discv5ReseedX86_64.Permission

namespace Discv5.Reseed.X86_64
open X86
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
set_option cbv.warning false

def linkedImage (a b c d : UInt8) : Array UInt8 :=
  (archive.toList.take 128 ++ [a,b,c,d] ++ archive.toList.drop 132).toArray

theorem linkedImage_of_branch (branch : UInt32) :
    image branch = linkedImage (UInt8.ofNat (branch.toNat / 256^0))
      (UInt8.ofNat (branch.toNat / 256)) (UInt8.ofNat (branch.toNat / 256^2))
      (UInt8.ofNat (branch.toNat / 256^3)) := by cbv

theorem linked_setup (a b c d : UInt8) :
    (offsets.take 29).map (decode (linkedImage a b c d)) = setupInstructions.map some := by
  cbv

theorem linked_setup_decode (branch : UInt32) :
    (offsets.take 29).map (decode (image branch)) = setupInstructions.map some := by
  rw [linkedImage_of_branch, linked_setup]

theorem image_extent (a b c d : UInt8) : (linkedImage a b c d).size = extent := by cbv

theorem fetch_loaded (base : Val) (branch : UInt32) (s : Cpu) (offset : Nat) (i : Instr)
    (pc : s.rip = base + BitVec.ofNat 64 offset) (present : offset ∈ offsets)
    (decoded : decode (image branch) offset = some i) (fits : offset + i.len ≤ extent)
    (loaded : WrapperLoaded base branch s.mem) :
    fetch base branch s = some i := by
  have small : offset < 2^64 := by unfold extent at fits; omega
  unfold fetch
  rw [pc, Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  have bytes : (List.range i.len).all (fun j =>
      s.mem.read (base + BitVec.ofNat 64 offset + BitVec.ofNat 64 j) ==
        (image branch)[offset + j]!.toBitVec) = true := by
    rw [List.all_eq_true]
    intro j hj
    have endByte := List.mem_range.mp hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, loaded _ (by omega), beq_self_eq_true]
  simp only [present, guard_true, decoded, pure]
  change (do
    guard (offset + i.len ≤ extent)
    guard (((List.range i.len).all fun j =>
      s.mem.read (base + BitVec.ofNat 64 offset + BitVec.ofNat 64 j) ==
        (image branch)[offset+j]!.toBitVec) = true)
    some i) = some i
  simp only [fits, bytes, guard_true, pure]
  rfl

end Discv5.Reseed.X86_64
