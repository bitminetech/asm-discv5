import Proofs.Discv5ShellCloseX86_64MacOSDispatch
import Proofs.Discv5ShellCloseX86_64MacOSEpilogue

namespace Discv5.ShellClose.X86_64.MacOS

open X86 Discv5.Baseline
open Discv5.ShellClose.Linux (Socket DescriptorTable closed slot)
open Discv5.ShellClose.MacOS (Completion)
open Discv5.Bucket.X86_64 (spillAddress spill_one_less read_write_word spillRegister spills)

set_option maxRecDepth 5500
set_option maxHeartbeats 3500000

def found (s : Cpu) : Val := s.mem.readSize .q s.regs.rdi

def ready (loader : Loader) (regs : Registers) (c : Completion) (s : Cpu) : Cpu :=
  if found s = closed then afterBranch s else closeReturn regs c (atClose loader regs s)

def pathTrace (loader : Loader) (regs : Registers) (s : Cpu) : List Observation :=
  if found s = closed then [] else callTrace (afterBranch s) ++ importTrace loader s ++ [closeEvent (atClose loader regs s)]

def trace (loader : Loader) (regs : Registers) (c : Completion) (s : Cpu) : List Observation :=
  headTrace s ++ pathTrace loader regs s ++ tailTrace (ready loader regs c s)

def terminal (loader : Loader) (regs : Registers) (c : Completion) (s : Cpu) : Cpu :=
  finalReturn s (ready loader regs c s)

theorem closeReturnPC {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) (regs : Registers) :
    (atClose loader regs s).mem.readSize .q (atClose loader regs s).regs.rsp = resume s.rip := by
  have facts := closeFacts entry regs
  rw [facts.2.1, facts.2.2.1]
  cases mode : loader.binding with
  | resolved =>
    simp only [closeMemory, mode, callMemory]
    exact read_write_word ..
  | unresolved =>
    simp only [closeMemory, mode, lateMemory, helperMemory, indexMemory]
    rw [bindPreservesStack entry _ (by decide) (by decide),
      stack_spill entry _ _ (by decide) (by decide) (by decide) (by decide) (by decide),
      stack_spill entry _ _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact read_write_word ..

theorem readyFacts {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) (regs : Registers) (c : Completion) :
    let u := ready loader regs c s
    u.ms = none ∧ Writes (allowedWrite s) s.mem u.mem ∧
      u.rip = resume s.rip ∧ u.regs.rsp = spillAddress s 7 := by
  have facts := afterBranchFacts entry
  dsimp only
  by_cases sentinel : found s = closed
  · have h : (slot owned == closed) = true := by
      rw [← entry.descriptor]
      exact beq_iff_eq.mpr sentinel
    rw [ready, if_pos sentinel]
    exact ⟨facts.1, facts.2.1.symm ▸ spillsWrites entry 6 (by decide),
      facts.2.2.2.2.2.trans (if_pos h), facts.2.2.1⟩
  · rw [ready, if_neg sentinel]
    have close := closeFacts entry regs
    refine ⟨close.1, close.2.1.symm ▸ closeMemoryWrites entry, closeReturnPC entry regs, ?_⟩
    change (atClose loader regs s).regs.rsp + 8#64 = spillAddress s 7
    rw [close.2.2.1, ← show spillAddress s 7 - 8#64 = spillAddress s 8 from spill_one_less _ _,
      BitVec.sub_add_cancel]

theorem executePath {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {regs : Registers} {c : Completion} {s : Cpu} (entry : Entry g loader owned table s) :
    Prefix s.rip (continuation s) loader regs c (afterBranch s) (pathTrace loader regs s)
      (ready loader regs c s) := by
  by_cases sentinel : found s = closed
  · simp only [pathTrace, ready, if_pos sentinel]
    exact .empty _
  · have openSocket : slot owned ≠ closed := entry.descriptor ▸ sentinel
    have call := executeOwnedCall (regs := regs) (c := c) entry openSocket
    have walk := executeImport (regs := regs) (c := c) entry
    have facts := closeFacts entry regs
    have api := executeClose (regs := regs) (c := c) (u := atClose loader regs s)
      entry facts.1 facts.2.2.2.2 (closeReturnPC entry regs)
    simp only [pathTrace, ready, if_neg sentinel, List.append_assoc]
    exact call.append (walk.append api)

theorem execute {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {regs : Registers} {c : Completion} {s : Cpu} (entry : Entry g loader owned table s) :
    Returned s.rip (continuation s) loader regs c s (trace loader regs c s) (terminal loader regs c s) := by
  have a := executeHead (regs := regs) (c := c) entry
  have b := executePath (regs := regs) (c := c) entry
  have facts := readyFacts entry regs c
  have d := executeTail (regs := regs) (c := c) entry facts.1 facts.2.1 facts.2.2.1 facts.2.2.2
  exact ⟨(a.append b).append d.1,d.2⟩

theorem tail_length (u : Cpu) : (tailTrace u).length = 9 := by
  simp [tailTrace, popTrace]

theorem trace_bound (loader : Loader) (regs : Registers) (c : Completion) (s : Cpu) :
    (trace loader regs c s).length ≤ 31 := by
  by_cases h : found s = closed <;> cases mode : loader.binding <;>
    simp [trace, headTrace, pathTrace, callTrace, branchTrace, prologueTrace, importTrace, helperTrace,
      h, mode, tail_length]

end Discv5.ShellClose.X86_64.MacOS
