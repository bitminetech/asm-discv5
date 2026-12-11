import Proofs.Discv5ShellNowARM64SystemImport

namespace Discv5.ShellNow.ARM64.System

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (savePair saveOrder savedBytes saved_length sp_aligned save_offset
  add_imm append_word_pair write64_bytes wordBytes)
open Discv5.Copy.ARM64 (writeBytes_append)

set_option maxHeartbeats 2200000
set_option maxRecDepth 6000

def firstSave (s : State) : State :=
  ((s.setMem (s.mem.writeBytes (stack s) (savedBytes s 1))).writeReg64 .sp (stack s)).advancePC

def saved (s : State) (pairs : Nat) : State :=
  let cur := (s.setMem (s.mem.writeBytes (stack s) (savedBytes s pairs))).writeReg64 .sp (stack s)
  (cur.writeReg64 (.gpr 29) (stack s)).setPC (sitePC s.pc (pairs+1))

def prologueTrace (s : State) : List Observation :=
  [⟨sitePC s.pc 0, none, some (stack s,16), none⟩, ⟨sitePC s.pc 1, none, none, none⟩,
   ⟨sitePC s.pc 2, none, some (stack s + 16#64,16), none⟩,
   ⟨sitePC s.pc 3, none, some (stack s + 32#64,16), none⟩,
   ⟨sitePC s.pc 4, none, some (stack s + 48#64,16), none⟩]

theorem site_succ (base : Address) (site : Nat) : sitePC base site + 4#64 = sitePC base (site + 1) := by
  unfold sitePC
  rw [BitVec.add_assoc, show 4#64 = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add, Nat.mul_succ]

theorem min_words (target : Target) : 11 ≤ (words target).length := by cases target <;> decide +kernel

private theorem save_initial {target : Target} {api : Address} {c : Completion} {s : State}
    (entry : Entry target api s) :
    Segment target s.pc api (continuation s) c s
      [⟨sitePC s.pc 0, none, some (stack s,16), none⟩] (firstSave s) := by
  have bound : 0 < (words target).length := by have := min_words target; omega
  have enc : (instructions target)[0]! = .stp .W64 (.gpr 29) .lr (.PreIndex .sp (-64)) := by
    cases target <;> rfl
  have left : s.mem.canWrite (stack s) 8 = true := by
    simpa only [BitVec.add_zero] using stack_writable entry (frame_refl s) 0 8 (by decide)
  have right : s.mem.canWrite (stack s + 8) 8 = true :=
    stack_writable entry (frame_refl s) 8 8 (by decide)
  have native : (program target s.pc).evalInst (instructions target)[0]! s = firstSave s := by
    rw [enc]
    change (if !s.spAligned then _ else _) = _
    rw [sp_aligned entry.stackAligned]
    change (if !(s.mem.canWrite (s.sp + (-64#64)) 8 && s.mem.canWrite (s.sp + (-64#64) + 8) 8)
      then s.setStatus (.Exception "permission fault")
      else ((savePair s (s.sp + (-64#64)) (.gpr 29) .lr).writeReg64 .sp (s.sp + (-64#64))).advancePC) = _
    rw [← BitVec.sub_eq_add_neg, show s.sp - 64#64 = stack s from rfl, left, right]
    change ((savePair s (stack s) (.gpr 29) .lr).writeReg64 .sp (stack s)).advancePC = _
    unfold savePair firstSave
    rw [write64_bytes, write64_bytes]
    change ((s.setMem ((s.mem.writeBytes (stack s) (wordBytes (s.readReg64 (.gpr 29)))).writeBytes
      (stack s + BitVec.ofNat 64 (wordBytes (s.readReg64 (.gpr 29))).length)
      (wordBytes (s.readReg64 .lr)))).writeReg64 .sp (stack s)).advancePC = _
    rw [← writeBytes_append]
    rfl
  have at0 : s.pc = sitePC s.pc 0 := by simp [sitePC]
  have run := main_step (c := c) entry ⟨0,bound⟩ at0 entry.running (frame_refl s) native
  rw [enc] at run
  change Segment target s.pc api (continuation s) c s
    [⟨s.pc, none, some (s.sp + (-64#64),16), none⟩] (firstSave s) at run
  have event : (⟨s.pc, none, some (s.sp + (-64#64),16), none⟩ : Observation) =
      ⟨sitePC s.pc 0, none, some (stack s,16), none⟩ := by
    rw [← BitVec.sub_eq_add_neg]
    exact congrArg (fun pc => (⟨pc, none, some (stack s,16), none⟩ : Observation)) at0
  exact event ▸ run

private theorem setup_fp {target : Target} {api : Address} {c : Completion} {s : State}
    (entry : Entry target api s) :
    Segment target s.pc api (continuation s) c (firstSave s)
      [⟨sitePC s.pc 1, none, none, none⟩] (saved s 1) := by
  have i : 1 < (words target).length := by have := min_words target; omega
  have enc : (instructions target)[1]! = .addSubImm .W64 .ADD (.gpr 29) .sp 0 false := by
    cases target <;> rfl
  have steps : (program target s.pc).evalInst (instructions target)[1]! (firstSave s) = saved s 1 := by
    rw [enc]
    have add : (program target s.pc).evalInst (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) (firstSave s) =
        ((firstSave s).writeReg64 (.gpr 29) (stack s + 0#64)).advancePC :=
      add_imm s.pc (firstSave s) (.gpr 29) .sp 0
    rw [add, BitVec.add_zero]
    change (((firstSave s).writeReg64 (.gpr 29) (stack s)).setPC (sitePC s.pc 1 + 4#64)) = _
    rw [site_succ]
    rfl
  have run := main_step (c := c) (u := firstSave s) entry ⟨1,i⟩ rfl entry.running
    (frame_saved s 1 (by decide)) steps
  rw [enc] at run
  exact run

private theorem save_next {target : Target} {api : Address} {c : Completion} {s : State}
    (entry : Entry target api s) (n : Nat) (low : 0 < n) (high : n < 4) :
    Segment target s.pc api (continuation s) c (saved s n)
      [⟨sitePC s.pc (n+1), none, some (stack s + BitVec.ofNat 64 (16*n),16), none⟩] (saved s (n+1)) := by
  have index : n+1 < (words target).length := by have := min_words target; omega
  have which : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  have enc : (instructions target)[n+1]! =
      .stp .W64 (saveOrder n).1 (saveOrder n).2 (.Offset .sp (BitVec.ofNat 64 (16*n))) := by
    rcases which with rfl | rfl | rfl <;> cases target <;> rfl
  have values : (saved s n).readReg64 (saveOrder n).1 = s.readReg64 (saveOrder n).1 ∧
      (saved s n).readReg64 (saveOrder n).2 = s.readReg64 (saveOrder n).2 := by
    rcases which with rfl | rfl | rfl <;> exact ⟨rfl,rfl⟩
  have frame : Frame s (saved s n).mem target := frame_saved s n (by omega)
  have left : (saved s n).mem.canWrite (stack s + BitVec.ofNat 64 (16*n)) 8 = true :=
    stack_writable entry frame (16*n) 8 (by omega)
  have right : (saved s n).mem.canWrite (stack s + BitVec.ofNat 64 (16*n) + 8#64) 8 = true := by
    rw [BitVec.add_assoc, show 8#64 = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
    exact stack_writable entry frame (16*n+8) 8 (by omega)
  have native : (program target s.pc).evalInst (instructions target)[n+1]! (saved s n) = saved s (n+1) := by
    rw [enc]
    have store : (program target s.pc).evalInst
        (.stp .W64 (saveOrder n).1 (saveOrder n).2 (.Offset .sp (BitVec.ofNat 64 (16*n)))) (saved s n) =
      (savePair (saved s n) (stack s + BitVec.ofNat 64 (16*n)) (saveOrder n).1 (saveOrder n).2).advancePC :=
      save_offset s.pc (saved s n) _ _ _ (sp_aligned (stack_aligned entry)) left right
    rw [store]
    unfold savePair
    rw [values.1, values.2]
    have merged := append_word_pair s.mem (stack s) (savedBytes s n)
      (s.readReg64 (saveOrder n).1) (s.readReg64 (saveOrder n).2)
    dsimp only at merged
    rw [saved_length] at merged
    change ((saved s n).setMem (((s.mem.writeBytes (stack s) (savedBytes s n)).write64
      (stack s + BitVec.ofNat 64 (16*n)) (s.readReg64 (saveOrder n).1)).write64
      (stack s + BitVec.ofNat 64 (16*n) + 8) (s.readReg64 (saveOrder n).2))).setPC
      (sitePC s.pc (n+1) + 4#64) = _
    rw [merged, site_succ]
    rfl
  have run := main_step (c := c) (u := saved s n) entry ⟨n+1,index⟩ rfl entry.running frame native
  rw [enc] at run
  exact run

theorem prologue {target : Target} {api : Address} {c : Completion} {s : State}
    (entry : Entry target api s) :
    Segment target s.pc api (continuation s) c s (prologueTrace s) (saved s 4) :=
  (save_initial entry).append ((setup_fp entry).append
    ((save_next entry 1 (by decide) (by decide)).append
      ((save_next entry 2 (by decide) (by decide)).append (save_next entry 3 (by decide) (by decide)))))

end Discv5.ShellNow.ARM64.System
