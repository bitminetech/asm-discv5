import Proofs.Discv5CandidateInsertX86_64Stack

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in spillAddress)

theorem local_valid {a : Authority} {s : Cpu} (entry : Entry a s) : (localLoan s).Valid := by
  change (statePtr s + 72#64).toNat + 32 ≤ 2^64
  have small : (statePtr s).toNat + 72 < 2^64 := by have := entry.localValid; omega
  rw [BitVec.toNat_add]
  simpa [Nat.mod_eq_of_lt small] using entry.localValid

theorem Frame.localByte {a : Authority} {s : Cpu} {m : Mem} (entry : Entry a s) (frame : Frame s m)
    (i : Nat) (within : i < 32) : m.read (localId s + BitVec.ofNat 64 i) = s.mem.read (localId s + BitVec.ofNat 64 i) := by
  apply frame
  intro inStack
  exact (entry.writableSeparate (localLoan s) (by simp)).1 _ (offset_in (local_valid entry) within) inStack

theorem Frame.nodeByte {a : Authority} {s : Cpu} {m : Mem} (entry : Entry a s) (frame : Frame s m)
    (i : Nat) (within : i < 32) : m.read (node s + BitVec.ofNat 64 i) = s.mem.read (node s + BitVec.ofNat 64 i) := by
  apply frame
  intro inStack
  exact (entry.writableSeparate (nodeLoan s) (by simp)).1 _ (offset_in entry.nodeValid (by omega : i < 104)) inStack

theorem Frame.continuation {a : Authority} {s : Cpu} {m : Mem} (entry : Entry a s) (frame : Frame s m) :
    m.readSize .q s.regs.rsp = continuation s := by
  unfold Discv5.CandidateInsert.X86_64.continuation
  apply Discv5.Bucket.X86_64.read_word_unchanged
  intro i hi
  apply frame
  intro inStack
  have apart := (entry.writableSeparate (returnSlot s) (by simp)).1
  exact apart _ (offset_in entry.returnValid hi) inStack

theorem call_slot_valid {a : Authority} {s : Cpu} (entry : Entry a s) :
    (Region.mk (spillAddress s 8) 8).Valid := by
  change (spillAddress s 8).toNat + 8 ≤ 2^64
  rw [slot_nat entry (by decide)]
  have enough := entry.stackLower
  have top := s.regs.rsp.isLt
  omega

theorem call_slot_aligned {a : Authority} {s : Cpu} (entry : Entry a s) :
    (spillAddress s 8).toNat % 16 = 8 := by
  rw [slot_nat entry (by decide)]
  have enough := entry.stackLower
  have aligned := entry.stackAligned
  omega

end Discv5.CandidateInsert.X86_64
