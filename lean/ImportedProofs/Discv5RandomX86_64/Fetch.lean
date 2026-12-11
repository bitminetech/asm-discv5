import ImportedProofs.Discv5RandomX86_64.Local

namespace Discv5.Random.X86_64
open X86

set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
set_option cbv.warning false

def linkedImage (a b c d : UInt8) : Array UInt8 :=
  (archive.toList.take 131 ++ [a,b,c,d] ++ archive.toList.drop 135).toArray

theorem linked_image (d : UInt32) :
    image d = linkedImage (UInt8.ofNat (d.toNat / 256^0))
      (UInt8.ofNat (d.toNat / 256)) (UInt8.ofNat (d.toNat / 256^2))
      (UInt8.ofNat (d.toNat / 256^3)) := by cbv

theorem linked_prologue (a b c d : UInt8) :
    (offsets.take 10).map (decode (linkedImage a b c d)) = prologue.map some := by
  cbv

theorem linked_branch (a b c d : UInt8) :
    ((offsets.drop 10).take 2).map (decode (linkedImage a b c d)) =
      [some testCount, some branchZero] := by cbv

theorem linked_prepare (a b c d : UInt8) :
    ((offsets.drop 12).take 17).map (decode (linkedImage a b c d)) =
      stageArgs.map some := by cbv

theorem linked_clamp (a b c d : UInt8) :
    ((offsets.drop 30).take 6).map (decode (linkedImage a b c d)) = clamp.map some := by cbv

theorem linked_transfer (a b c d : UInt8) :
    decode (linkedImage a b c d) 158 = some transfer := by cbv

theorem linked_back (a b c d : UInt8) :
    ((offsets.drop 37).take 2).map (decode (linkedImage a b c d)) = back.map some := by cbv

theorem linked_restore (a b c d : UInt8) :
    (offsets.drop 39).map (decode (linkedImage a b c d)) =
      Discv5.Reseed.X86_64.restoreInstructions.map some := by cbv

theorem fetch_loaded (base : Val) (branch : UInt32) (s : Cpu) (offset : Nat) (i : Instr)
    (pc : s.rip = base + BitVec.ofNat 64 offset) (present : offset ∈ offsets)
    (decoded : decode (image branch) offset = some i) (fits : offset + i.len ≤ extent)
    (loaded : Loaded base branch s.mem) :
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

end Discv5.Random.X86_64
