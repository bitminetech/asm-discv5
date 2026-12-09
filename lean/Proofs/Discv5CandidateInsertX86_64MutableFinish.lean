import Proofs.Discv5CandidateInsertX86_64CountWrite
import Proofs.Discv5CandidateInsertX86_64Finish

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress spillRegister spill_one_less pop_effect return_effect offset_in)
set_option maxHeartbeats 250000
set_option Elab.async false
set_option linter.unusedSimpArgs false

private theorem mutable_pop_inst (n : Nat) (fit : n < 6) :
    instructionAt (popSite n) = ⟨.pop .q (.reg (spillRegister (5 - n))), if n < 4 then 2 else 1⟩ ∧
    BitVec.ofNat 64 offsets[(popSite n).val]! + BitVec.ofNat 64 (if n < 4 then 2 else 1) =
      BitVec.ofNat 64 offsets[(popSite (n + 1)).val]! := by
  have isOne : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases isOne with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem mutable_pop_step {a : Authority} {initial s : Cpu} (entry : Entry a initial)
    (live : s.ms = none) (frame : MutableFrame initial s.mem) (n : Nat) (fit : n < 6) :
    Replay initial.rip (continuation initial) (afterPop initial s n) [popEvent initial n]
      (afterPop initial s (n + 1)) := by
  let u := afterPop initial s n
  obtain ⟨instruction, next⟩ := mutable_pop_inst n fit
  have nextSP : u.regs.rsp + 8#64 = spillAddress initial (6 - (n + 1)) := by
    change spillAddress initial (6 - n) + 8#64 = _
    rw [← show 6 - (n + 1) + 1 = 6 - n by omega, ← spill_one_less, BitVec.sub_add_cancel]
  have readValue : u.mem.readSize .q u.regs.rsp = initial.regs.get (spillRegister (5 - n)) := by
    change s.mem.readSize .q (spillAddress initial (6 - n)) = _
    rw [← show 5 - n + 1 = 6 - n by omega]
    exact frame.saved _ (by omega)
  have executed : step (instructionAt (popSite n)) u = afterPop initial s (n + 1) := by
    rw [instruction, pop_effect u _ _ live, readValue, nextSP]
    have nextPC := site_add initial.rip (popSite n) (popSite (n + 1))
      (BitVec.ofNat 64 (if n < 4 then 2 else 1)) next
    change (Cpu.setReg (Cpu.setReg u .q .rsp _) .q _ _).setRip
      (sitePC initial.rip (popSite n) + _) = _
    rw [nextPC]
    have splitN : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases splitN with h | h | h | h | h | h <;>
      simp [u, afterPop, h, restoreRegs, spillRegister, Cpu.setReg, Cpu.setRip, Regs.set, Regs.get, Value.writeView_q]
  have one := retireAt (u := u) entry (popSite n) (frame.caller entry) live rfl executed
  simpa only [instruction, observe, popEvent] using one

theorem mutable_pops {a : Authority} {initial s : Cpu} (entry : Entry a initial)
    (live : s.ms = none) (frame : MutableFrame initial s.mem) (n : Nat) (fit : n ≤ 6) :
    Replay initial.rip (continuation initial) (afterPop initial s 0)
      (popTrace initial n) (afterPop initial s n) := by
  induction n with
  | zero => exact .done _
  | succ n ih => exact (ih (by omega)).append (mutable_pop_step entry live frame n (by omega))

theorem mutableContinuation {a : Authority} {s : Cpu} {m : Mem} (entry : Entry a s) (frame : MutableFrame s m) :
    m.readSize .q s.regs.rsp = continuation s := by
  unfold continuation
  apply Discv5.Bucket.X86_64.read_word_unchanged
  intro i hi
  apply frame.outside
  · intro hit
    exact (entry.writableSeparate (returnSlot s) (by simp)).1 _ (offset_in entry.returnValid hi) hit
  · intro hit
    exact (entry.writableSeparate (returnSlot s) (by simp)).2 _ (offset_in entry.returnValid hi) hit

theorem mutableFinish {a : Authority} {initial s : Cpu} (entry : Entry a initial)
    (start : MutableCursor initial 65 s) (sp : s.regs.rsp = spillAddress initial 7) :
    ∃ t, Replay initial.rip (continuation initial) s (finishTrace initial) t ∧
      ABIFrame initial t ∧ MutableFrame initial t.mem ∧ ambient t = ambient initial ∧ t.regs.rax = s.regs.rax ∧ t.mem = s.mem := by
  have p25 := start.arithmeticAt (j := 66) entry .add (.inl rfl) .rsp 8 4 rfl (by decide)
  let u := arithmetic s .add .rsp 8 (sitePC initial.rip 66)
  have newSP : u.regs.rsp = spillAddress initial 6 := by
    change s.regs.rsp + 8#64 = _
    rw [sp, ← spill_one_less, BitVec.sub_add_cancel]
  have zero : afterPop initial u 0 = u := by
    change {u with regs := {u.regs with rsp := spillAddress initial 6}} = u
    rw [← newSP]
  let v := afterPop initial u 6
  have spV : v.regs.rsp = initial.regs.rsp := by
    change spillAddress initial 0 = _
    simp [spillAddress]
  have link : Discv5.Bucket.X86_64.continuation v = continuation initial := by
    change v.mem.readSize .q v.regs.rsp = _
    rw [spV]
    exact mutableContinuation entry p25.2.frame
  let t := finishState initial u
  have executed : step (instructionAt 72) v = t := by
    change step ⟨.ret, 1⟩ v = _
    rw [return_effect v p25.2.live (by rw [link]; exact entry.returnCanonical), link, spV]
    rfl
  have tail := retireAt (u := v) entry 72 (p25.2.frame.caller entry) p25.2.live rfl executed
  change Replay initial.rip (continuation initial) v [⟨sitePC initial.rip 72, 1, some (v.regs.rsp, 8), none⟩] t at tail
  rw [spV] at tail
  have restored := mutable_pops (s := u) entry p25.2.live p25.2.frame 6 (by decide)
  rw [zero] at restored
  have body : Replay initial.rip (continuation initial) s (finishTrace initial) t :=
    (p25.1.append restored).append tail
  have frame : ABIFrame initial t := finished_frame initial u p25.2.live
  have memory : MutableFrame initial t.mem := p25.2.frame
  have unchanged : ambient t = ambient initial := p25.2.stable
  have result : t.regs.rax = s.regs.rax := finished_rax initial u
  exact ⟨t, body, frame, memory, unchanged, result, rfl⟩

end Discv5.CandidateInsert.X86_64
