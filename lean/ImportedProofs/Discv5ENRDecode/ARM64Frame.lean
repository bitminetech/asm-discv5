import ImportedProofs.Discv5ENRDecode.ARM64Fetch
import Proofs.Discv5BucketARM64Prologue

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Crypto.ARM64.Imported (codeLoaded_iff)
open Discv5.Bucket.ARM64 (savedBytes saved_length saveOrder savePair append_word_pair)
open Discv5.Copy.ARM64 (writeBytes_allPerm writeBytes_outside)

set_option maxRecDepth 32768
set_option maxHeartbeats 900000

def frameBase (s : State) : BitVec 64 := s.sp - 112

private def pushedLink (s : State) : State :=
  ((s.setMem (s.mem.writeBytes (frameBase s) (savedBytes s 1))).writeReg64 .sp (frameBase s)).advancePC

private def pushedFrame (s : State) (pairs : Nat) : State :=
  let sp := frameBase s
  let parked := (s.setMem (s.mem.writeBytes sp (savedBytes s pairs))).writeReg64 .sp sp
  (parked.writeReg64 .x29 sp).setPC (s.pc + BitVec.ofNat 64 (4 * (pairs + 1)))

private theorem pushedLoaded {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (loaded : (program base target).CodeLoaded s.mem)
    (apart : ∀ i < (program base target).code.length, ∀ j < 96,
      base + BitVec.ofNat 64 i ≠ frameBase s + BitVec.ofNat 64 j)
    (n : Nat) (bound : n ≤ 6) :
    (program base target).CodeLoaded (s.mem.writeBytes (frameBase s) (savedBytes s n)) := by
  obtain ⟨align, valid, code⟩ := codeLoaded_iff.mp loaded
  refine codeLoaded_iff.mpr ⟨align, valid, ?_⟩
  intro i hi
  have same := writeBytes_outside s.mem (frameBase s) (base + BitVec.ofNat 64 i) (savedBytes s n) (by
    rintro ⟨j, hj, equal⟩
    rw [saved_length] at hj
    exact apart i hi j (by omega) equal)
  change (s.mem.writeBytes (frameBase s) (savedBytes s n)).cells
    ((program base target).base + BitVec.ofNat 64 i) = s.mem.cells
    ((program base target).base + BitVec.ofNat 64 i) at same
  simpa only [Memory.read8, Memory.perm, Memory.isLazyFree, same] using code i hi

private theorem saveStep {base : BitVec 64} {target : Callee → BitVec 64} {s : State} {k : Nat}
    (pc : s.pc = base)
    (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded (pushedFrame s k).mem)
    (align : (frameBase s).toNat % 16 = 0)
    (left : s.mem.canWrite (frameBase s + BitVec.ofNat 64 (16 * k)) 8 = true)
    (right : s.mem.canWrite (frameBase s + BitVec.ofNat 64 (16 * k) + 8) 8 = true)
    (positive : 0 < k) (bound : k < 6) :
    Step (program base target) (pushedFrame s k) (pushedFrame s (k + 1)) := by
  let st := pushedFrame s k
  let addr := frameBase s + BitVec.ofNat 64 (16 * k)
  let op := Instr.stp .W64 (saveOrder k).1 (saveOrder k).2 (.Offset .sp (BitVec.ofNat 64 (16 * k)))
  have casesK : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  have word : instruction base target (k + 1) = some op := by
    rcases casesK with rfl | rfl | rfl | rfl | rfl <;> rw [fixedInstruction (by decide)] <;> decide +kernel
  have values : st.readReg64 (saveOrder k).1 = s.readReg64 (saveOrder k).1 ∧
      st.readReg64 (saveOrder k).2 = s.readReg64 (saveOrder k).2 := by
    rcases casesK with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have stPC : st.pc = base + BitVec.ofNat 64 (4 * (k + 1)) := by
    change s.pc + _ = _
    rw [pc]
  have aligned : st.spAligned = true := Discv5.Bucket.ARM64.sp_aligned align
  have grantA : st.mem.canWrite addr 8 = true := by
    change (s.mem.writeBytes (frameBase s) (savedBytes s k)).canWrite addr 8 = true
    unfold Memory.canWrite at left ⊢
    rw [writeBytes_allPerm]
    exact left
  have grantB : st.mem.canWrite (addr + 8) 8 = true := by
    change (s.mem.writeBytes (frameBase s) (savedBytes s k)).canWrite (addr + 8) 8 = true
    unfold Memory.canWrite at right ⊢
    rw [writeBytes_allPerm]
    exact right
  have next : (program base target).evalInst op st = pushedFrame s (k + 1) := by
    have saved := Discv5.Bucket.ARM64.save_offset base st (BitVec.ofNat 64 (16 * k))
      (saveOrder k).1 (saveOrder k).2 aligned grantA grantB
    change execInstWithSvc noSyscalls op st = _ at saved ⊢
    rw [saved]
    unfold savePair
    rw [values.1, values.2]
    have merged := append_word_pair s.mem (frameBase s) (savedBytes s k)
      (s.readReg64 (saveOrder k).1) (s.readReg64 (saveOrder k).2)
    rw [saved_length] at merged
    change ((st.setMem (((s.mem.writeBytes (frameBase s) (savedBytes s k)).write64 addr
      (s.readReg64 (saveOrder k).1)).write64 (addr + 8) (s.readReg64 (saveOrder k).2))).advancePC) = _
    rw [merged]
    have afterPC : s.pc + BitVec.ofNat 64 (4 * (k + 1)) + 4#64 =
        s.pc + BitVec.ofNat 64 (4 * (k + 1 + 1)) := by
      rw [BitVec.add_assoc]
      rw [← BitVec.ofNat_add, show 4 * (k + 1) + 4 = 4 * (k + 1 + 1) by omega]
    simp only [st, pushedFrame, State.setMem, State.setPC, State.advancePC, afterPC]
    rfl
  rw [← next]
  exact stepLoaded (by omega) word stPC loaded live

/-- Alignment survives the modular stack adjustment, including when the
one-past-end incoming stack pointer is zero. -/
theorem frameBase_aligned (s : State) (aligned : s.sp.toNat % 16 = 0) :
    (frameBase s).toNat % 16 = 0 := by
  rw [frameBase, BitVec.sub_eq_add_neg, BitVec.toNat_add]
  rw [show (-(112 : BitVec 64)).toNat = 18446744073709551504 by decide +kernel]
  omega

/-- At the native entry the first seven instructions save six register pairs
to the private frame, install the frame pointer and leave x0 through x2 intact. -/
theorem saveFrame {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (aligned : s.sp.toNat % 16 = 0)
    (write : ∀ n, n + 8 ≤ 96 → s.mem.canWrite (frameBase s + BitVec.ofNat 64 n) 8 = true)
    (apart : ∀ i < (program base target).code.length, ∀ j < 96,
      base + BitVec.ofNat 64 i ≠ frameBase s + BitVec.ofNat 64 j) :
    ∃ t, Steps (program base target) s t ∧ t.pc = base + 0x1c ∧ t.sp = frameBase s ∧
      t.status = .Running ∧ t.mem = s.mem.writeBytes (frameBase s) (savedBytes s 6) ∧
      (program base target).CodeLoaded t.mem ∧ t.readReg64 .x0 = s.readReg64 .x0 ∧
      t.readReg64 .x1 = s.readReg64 .x1 ∧ t.readReg64 .x2 = s.readReg64 .x2 := by
  have first : instruction base target 0 = some (.stp .W64 .x29 .lr (.PreIndex .sp (-112))) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have fp : instruction base target 1 = some (.addSubImm .W64 .ADD .x29 .sp 0 false) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have room := frameBase_aligned s aligned
  have save : Step (program base target) s (pushedLink s) := by
    let op := Instr.stp .W64 .x29 .lr (.PreIndex .sp (-112))
    have step := stepLoaded (by decide) first (by simpa using pc) loaded live
    have st : (program base target).evalInst op s = pushedLink s := by
      have sp := Discv5.Bucket.ARM64.sp_aligned aligned
      have left : s.mem.canWrite (frameBase s) 8 = true := by simpa using write 0 (by decide)
      have right : s.mem.canWrite (frameBase s + 8#64) 8 = true := write 8 (by decide)
      have pre : s.sp + 0xffffffffffffff90#64 = frameBase s := by
        simp only [frameBase, BitVec.sub_eq_add_neg]
        rfl
      have written := append_word_pair s.mem (frameBase s) [] (s.readReg64 .x29) (s.readReg64 .lr)
      have placed : (s.mem.write64 (frameBase s) (s.readReg64 .x29)).write64
          (frameBase s + 8#64) (s.readReg64 .lr) = s.mem.writeBytes (frameBase s) (savedBytes s 1) := by
        simpa [savedBytes, saveOrder] using written
      change execInstWithSvc noSyscalls op s = _
      simp [op, execInstWithSvc, execStp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
        sp, evalAddrMode, pre, left, right, Memory.writeSized, placed, pushedLink]
    rw [st] at step
    exact step
  have framePointer : Step (program base target) (pushedLink s) (pushedFrame s 1) := by
    have onePC : (pushedLink s).pc = base + 4 := by
      change s.pc + 4 = base + 4
      rw [pc]
    have step := stepLoaded (by decide) fp onePC
      (show (program base target).CodeLoaded (pushedLink s).mem from pushedLoaded loaded apart 1 (by decide))
      (show (pushedLink s).status = .Running from live)
    have st : (program base target).evalInst (.addSubImm .W64 .ADD .x29 .sp 0 false) (pushedLink s) =
        pushedFrame s 1 := by
      have move := Discv5.Bucket.ARM64.add_imm base (pushedLink s) .x29 .sp 0
      change execInstWithSvc noSyscalls (.addSubImm .W64 .ADD .x29 .sp 0 false) (pushedLink s) =
        _ at move ⊢
      rw [move]
      change ((pushedLink s).writeReg64 .x29 (frameBase s + 0#64)).advancePC = _
      rw [BitVec.add_zero]
      simp [pushedLink, pushedFrame, State.advancePC, State.setPC, State.writeReg64, State.setMem, BitVec.add_assoc]
    rwa [st] at step
  have saves : ∀ k ≤ 5, Steps (program base target) (pushedFrame s (6 - k)) (pushedFrame s 6) := by
    intro k hk
    induction k with
    | zero => exact .refl _
    | succ n ih =>
      have lo : 0 < 6 - (n + 1) := by omega
      have hi : 6 - (n + 1) < 6 := by omega
      have st := saveStep pc live (pushedLoaded loaded apart _ (by omega)) room
        (write (16 * (6 - (n + 1))) (by omega)) (show s.mem.canWrite
          (frameBase s + BitVec.ofNat 64 (16 * (6 - (n + 1))) + 8) 8 = true by
          rw [BitVec.add_assoc]
          change s.mem.canWrite (frameBase s + (BitVec.ofNat 64 (16 * (6 - (n + 1))) + BitVec.ofNat 64 8)) 8 = true
          rw [← BitVec.ofNat_add]
          exact write _ (by omega)) lo hi
      rw [show 6 - (n + 1) + 1 = 6 - n by omega] at st
      exact .step st (ih (by omega))
  exact ⟨pushedFrame s 6, .step save (.step framePointer (saves 5 (by decide))),
    by change s.pc + 0x1c = _; rw [pc], rfl, live, rfl, pushedLoaded loaded apart 6 (by decide), rfl, rfl, rfl⟩

end Discv5.ENRDecode.ARM64
