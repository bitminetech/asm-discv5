import Proofs.Discv5ShellSendX86_64LinuxSaved
import Proofs.Discv5BucketX86_64Execute

namespace Discv5.ShellSend.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.Zero.X86_64 (Grants)
open Discv5.Bucket.X86_64 (spillAddress spillRegister spill_one_less pop_effect immediate_add return_effect)

set_option maxRecDepth 4000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def popRegister (n : Nat) : GPR := spillRegister (5 - n)
def popLength (n : Nat) : Nat := if n < 4 then 2 else 1
def popInstruction (n : Nat) : Instr := ⟨.pop .q (.reg (popRegister n)), popLength n⟩
theorem pop_facts (u : Cpu) (n : Nat) (fit : n < 6) (live : u.ms = none) :
    let v := step (popInstruction n) u
    v.ms = none ∧ v.mem = u.mem ∧ v.regs.rsp = u.regs.rsp + 8#64 ∧
      v.rip = u.rip + BitVec.ofNat 64 (popLength n) := by
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [popInstruction, popRegister, popLength, spillRegister, pop_effect, live,
      Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView]

theorem pop_register_effect (u : Cpu) (n k : Nat) (nf : n < 6) (kf : k < 6) (live : u.ms = none) :
    (step (popInstruction n) u).regs.get (spillRegister k) =
      if k = 5 - n then u.mem.readSize .q u.regs.rsp else u.regs.get (spillRegister k) := by
  have ns : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  have ks : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases ns with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ks with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [popInstruction, popRegister, popLength, spillRegister, pop_effect, live,
      Cpu.setReg, Cpu.setRip, Regs.set, Regs.get, Value.writeView]

def popState (u : Cpu) : Nat → Cpu
  | 0 => u
  | n + 1 => step (popInstruction n) (popState u n)
def popTrace (u : Cpu) : Nat → List Observation
  | 0 => []
  | n + 1 => popTrace u n ++ [.ordinary ⟨(popState u n).rip, popLength n, some ((popState u n).regs.rsp, 8), none⟩]

theorem pop_slot (n : Nat) (fit : n < 6) :
    archiveInstruction (⟨39+n, by change 39+n < 46; omega⟩ : Site) = .user (popInstruction n) ∧
    offset ⟨39+n, by change 39+n < 46; omega⟩ + popLength n = offset ⟨39+(n+1), by change 39+(n+1) < 46; omega⟩ := by
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> rfl

theorem pop_properties (s u : Cpu) (startPC : u.rip = pcAt s.rip ⟨39, by decide⟩)
    (startSP : u.regs.rsp = spillAddress s 6) (live : u.ms = none) (n : Nat) (fit : n ≤ 6) :
    (popState u n).ms = none ∧ (popState u n).mem = u.mem ∧
      (popState u n).regs.rsp = spillAddress s (6-n) ∧
      (popState u n).rip = pcAt s.rip ⟨39+n, by change 39+n < 46; omega⟩ := by
  induction n with
  | zero => exact ⟨live, rfl, startSP, startPC⟩
  | succ n ih =>
    have old := ih (by omega)
    have prop := pop_facts (popState u n) n (by omega) old.1
    change (step (popInstruction n) (popState u n)).ms = none ∧
      (step (popInstruction n) (popState u n)).mem = u.mem ∧
      (step (popInstruction n) (popState u n)).regs.rsp = spillAddress s (6-(n+1)) ∧
      (step (popInstruction n) (popState u n)).rip = pcAt s.rip ⟨39+(n+1), by change 39+(n+1) < 46; omega⟩
    refine ⟨prop.1, prop.2.1.trans old.2.1, ?_, ?_⟩
    · rw [prop.2.2.1, old.2.2.1]
      rw [← show 6 - (n+1) + 1 = 6-n by omega, ← spill_one_less, BitVec.sub_add_cancel]
    · rw [prop.2.2.2, old.2.2.2]
      unfold pcAt
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have next := (pop_slot n (by omega)).2
      unfold offset at next
      rw [next]

theorem pop_replay {g : Grants} {table socket action s u} (entry : Entry g table socket action s)
    (c : SendCompletion) (startPC : u.rip = pcAt s.rip ⟨39, by decide⟩)
    (startSP : u.regs.rsp = spillAddress s 6) (live : u.ms = none) (stable : Frame s u)
    (n : Nat) (fit : n ≤ 6) :
    Replay c s.rip (continuation s) u (popTrace u n) [] (popState u n) := by
  induction n with
  | zero => exact .done _
  | succ n ih =>
    have old := pop_properties s u startPC startSP live n (by omega)
    let i : Site := ⟨39+n, by change 39+n < 46; omega⟩
    have frame : Frame s (popState u n) := by
      intro a outside
      rw [old.2.1]
      exact stable a outside
    have run := userStep entry c i (popInstruction n) (pop_slot n (by omega)).1 old.1 frame old.2.2.2 rfl
    have obs : observe (popState u n) (popInstruction n) =
        ⟨(popState u n).rip, popLength n, some ((popState u n).regs.rsp, 8), none⟩ := by
      have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [obs] at run
    exact (ih (by omega)).append run

theorem pops_register (s u : Cpu) (startPC : u.rip = pcAt s.rip ⟨39, by decide⟩)
    (startSP : u.regs.rsp = spillAddress s 6) (live : u.ms = none) (n k : Nat) (nf : n ≤ 6) (kf : k < 6) :
    (popState u n).regs.get (spillRegister k) =
      if 6-k ≤ n then u.mem.readSize .q (spillAddress s (k+1)) else u.regs.get (spillRegister k) := by
  induction n with
  | zero => simp [popState, show ¬6-k ≤ 0 by omega]
  | succ n ih =>
    have props := pop_properties s u startPC startSP live n (by omega)
    change (step (popInstruction n) (popState u n)).regs.get (spillRegister k) = _
    rw [pop_register_effect _ n k (by omega) kf props.1]
    by_cases current : k = 5-n
    · rw [if_pos current, props.2.1, props.2.2.1]
      have idx : 6-n = k+1 := by omega
      have eligible : 6-k ≤ n+1 := by omega
      rw [if_pos eligible, idx]
    · simp only [current, if_false]
      rw [ih (by omega)]
      have matchCond : (6-k ≤ n) ↔ (6-k ≤ n+1) := by omega
      simp [matchCond]

theorem pops_rax (s u : Cpu) (startPC : u.rip = pcAt s.rip ⟨39, by decide⟩)
    (startSP : u.regs.rsp = spillAddress s 6) (live : u.ms = none) (n : Nat) (fit : n ≤ 6) :
    (popState u n).regs.rax = u.regs.rax := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have old := pop_properties s u startPC startSP live n (by omega)
    change (step (popInstruction n) (popState u n)).regs.rax = _
    have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [popInstruction, popRegister, popLength, spillRegister, pop_effect, old.1,
        Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView, ih (by omega)]

def returned (s u : Cpu) : Cpu :=
  ((popState u 6).setReg .q .rsp (s.regs.rsp + 8#64)).setRip (continuation s)

theorem returned_saved (s u : Cpu) (startPC : u.rip = pcAt s.rip ⟨39, by decide⟩)
    (startSP : u.regs.rsp = spillAddress s 6) (live : u.ms = none)
    (saved : ∀ k < 6, u.mem.readSize .q (spillAddress s (k+1)) = s.regs.get (spillRegister k))
    (k : Nat) (fit : k < 6) :
    (returned s u).regs.get (spillRegister k) = s.regs.get (spillRegister k) := by
  have value := pops_register s u startPC startSP live 6 k (by decide) fit
  have loaded : (popState u 6).regs.get (spillRegister k) = s.regs.get (spillRegister k) := by
    simpa [show 6-k ≤ 6 by omega, saved k fit] using value
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simpa [returned, spillRegister, Cpu.setReg, Cpu.setRip, Regs.set, Regs.get, Value.writeView] using loaded

theorem return_replay {g : Grants} {table socket action s u}
    (entry : Entry g table socket action s) (c : SendCompletion)
    (startPC : u.rip = pcAt s.rip ⟨39, by decide⟩) (startSP : u.regs.rsp = spillAddress s 6)
    (live : u.ms = none) (stable : Frame s u) :
    Replay c s.rip (continuation s) (popState u 6)
      [.ordinary (observe (popState u 6) ⟨.ret, 1⟩)] [] (returned s u) := by
  have props := pop_properties s u startPC startSP live 6 (by decide)
  have ptr : (popState u 6).regs.rsp = s.regs.rsp := by
    simpa [spillAddress] using props.2.2.1
  have ret : Discv5.Bucket.X86_64.continuation (popState u 6) = continuation s := by
    change (popState u 6).mem.readSize .q (popState u 6).regs.rsp = _
    rw [props.2.1, ptr, return_word entry stable]
  have canon : canonical (Discv5.Bucket.X86_64.continuation (popState u 6)) = true := by
    rw [ret]
    exact entry.resume.1
  have execution : step ⟨.ret, 1⟩ (popState u 6) = returned s u := by
    rw [return_effect _ props.1 canon, ptr, ret]
    rfl
  have frame : Frame s (popState u 6) := by
    intro a outside
    rw [props.2.1]
    exact stable a outside
  exact userStep entry c ⟨45, by decide⟩ _ rfl props.1 frame props.2.2.2 execution

theorem popTrace_length (s : Cpu) (n : Nat) : (popTrace s n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [popTrace, ih]

theorem pop_trace_expected (s u : Cpu) (startPC : u.rip = pcAt s.rip ⟨39, by decide⟩)
    (startSP : u.regs.rsp = spillAddress s 6) (live : u.ms = none) (n : Nat) (fit : n ≤ 6) :
    popTrace u n = popTraceExpected s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have facts := pop_properties s u startPC startSP live n (by omega)
    unfold popTrace
    rw [ih (by omega), facts.2.2.1, facts.2.2.2]
    simp [popTraceExpected, List.range_succ, ordinaryAt, pcAt, popLength]

theorem return_trace_expected (s u : Cpu) (sp : u.regs.rsp = spillAddress s 0)
    (pc : u.rip = pcAt s.rip ⟨45, by decide⟩) :
    [.ordinary (observe u ⟨.ret, 1⟩)] = returnTrace s := by
  simp [returnTrace, ordinaryAt, observe, pc, pcAt, linuxOffsets, sp, spillAddress]

end Discv5.ShellSend.X86_64.Linux
