import Proofs.Discv5ShellCloseX86_64MacOSHelper

namespace Discv5.ShellClose.X86_64.MacOS

open X86 Discv5.Baseline
open Discv5.ShellClose.Linux (Socket DescriptorTable)
open Discv5.ShellClose.MacOS (Completion)
open Discv5.Bucket.X86_64 (spillAddress spillRegister spill_one_less pop_effect)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def popRegister (n : Nat) : GPR := spillRegister (5 - n)
def popLength (n : Nat) : Nat := if n < 4 then 2 else 1
def popInstruction (n : Nat) : Instr := ⟨.pop .q (.reg (popRegister n)), popLength n⟩
def popState (u : Cpu) : Nat → Cpu
  | 0 => u
  | n + 1 => step (popInstruction n) (popState u n)
def popTrace (u : Cpu) : Nat → List Observation
  | 0 => []
  | n + 1 => popTrace u n ++ [⟨(popState u n).rip, popLength n, [((popState u n).regs.rsp, 8)], [], none⟩]

theorem pop_facts (u : Cpu) (n : Nat) (fit : n < 6) (live : u.ms = none) :
    let v := step (popInstruction n) u
    v.ms = none ∧ v.mem = u.mem ∧ v.regs.rsp = u.regs.rsp + 8#64 ∧
      v.rip = u.rip + BitVec.ofNat 64 (popLength n) := by
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [popInstruction, popRegister, popLength, spillRegister, pop_effect, live,
      Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView]

theorem pop_slot (n : Nat) (fit : n < 6) :
    (wrap (16+n) (by omega)).opcode = popInstruction n ∧
    mainOffsets[16+n]! + popLength n = mainOffsets[16+(n+1)]! := by
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> rfl

theorem pop_properties (s u : Cpu) (startPC : u.rip = (wrap 16).address s.rip)
    (startSP : u.regs.rsp = spillAddress s 6) (live : u.ms = none) (n : Nat) (fit : n ≤ 6) :
    (popState u n).ms = none ∧ (popState u n).mem = u.mem ∧
      (popState u n).regs.rsp = spillAddress s (6-n) ∧
      (popState u n).rip = (wrap (16+n) (by omega)).address s.rip := by
  induction n with
  | zero => exact ⟨live, rfl, startSP, startPC⟩
  | succ n ih =>
    have old := ih (by omega)
    have prop := pop_facts (popState u n) n (by omega) old.1
    change (step (popInstruction n) (popState u n)).ms = none ∧
      (step (popInstruction n) (popState u n)).mem = u.mem ∧
      (step (popInstruction n) (popState u n)).regs.rsp = spillAddress s (6-(n+1)) ∧
      (step (popInstruction n) (popState u n)).rip = (wrap (16+(n+1)) (by omega)).address s.rip
    refine ⟨prop.1, prop.2.1.trans old.2.1, ?_, ?_⟩
    · rw [prop.2.2.1, old.2.2.1]
      rw [← show 6 - (n+1) + 1 = 6-n by omega, ← spill_one_less, BitVec.sub_add_cancel]
    · rw [prop.2.2.2, old.2.2.2]
      change s.rip + BitVec.ofNat 64 mainOffsets[16+n]! + BitVec.ofNat 64 (popLength n) =
        s.rip + BitVec.ofNat 64 mainOffsets[16+(n+1)]!
      have next := (pop_slot n (by omega)).2
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, next]

theorem pop_register_effect (u : Cpu) (n k : Nat) (nf : n < 6) (kf : k < 6) (live : u.ms = none) :
    (step (popInstruction n) u).regs.get (spillRegister k) =
      if k = 5 - n then u.mem.readSize .q u.regs.rsp else u.regs.get (spillRegister k) := by
  have ns : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  have ks : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases ns with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ks with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [popInstruction, popRegister, popLength, spillRegister, pop_effect, live,
      Cpu.setReg, Cpu.setRip, Regs.set, Regs.get, Value.writeView]

theorem pops_register (s u : Cpu) (startPC : u.rip = (wrap 16).address s.rip)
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

theorem pops_rax (s u : Cpu) (startPC : u.rip = (wrap 16).address s.rip)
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

theorem pop_replay {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {regs : Registers} {c : Completion} {s u : Cpu} (entry : Entry g loader owned table s)
    (startPC : u.rip = (wrap 16).address s.rip) (startSP : u.regs.rsp = spillAddress s 6)
    (live : u.ms = none) (stable : Stable s u.mem) (n : Nat) (fit : n ≤ 6) :
    Prefix s.rip (continuation s) loader regs c u (popTrace u n) (popState u n) := by
  induction n with
  | zero => exact .empty _
  | succ n ih =>
    have old := pop_properties s u startPC startSP live n (by omega)
    let site := wrap (16+n) (by omega)
    have code : Stable s (popState u n).mem := by
      rw [old.2.1]
      exact stable
    have inst : site.opcode = popInstruction n := (pop_slot n (by omega)).1
    have effect : step site.opcode (popState u n) = popState u (n+1) := by rw [inst]; rfl
    have run := executeSite (regs := regs) (c := c) entry site old.1 code old.2.2.2 effect
    rw [inst] at run
    have obs : observe (popState u n) (popInstruction n) =
        ⟨(popState u n).rip, popLength n, [((popState u n).regs.rsp, 8)], [], none⟩ := by
      have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [obs] at run
    exact (ih (by omega)).append run

end Discv5.ShellClose.X86_64.MacOS
