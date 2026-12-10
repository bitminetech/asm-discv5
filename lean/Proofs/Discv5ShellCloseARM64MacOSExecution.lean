import Proofs.Discv5ShellCloseARM64MacOSRestore

namespace Discv5.ShellClose.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ShellClose.Linux (Socket DescriptorTable closed slot)
open Discv5.ShellClose.MacOS (Completion)
open Discv5.ShellNow.ARM64.System (sitePC saved)
open Discv5.Bucket.ARM64 (read64_write64)

set_option maxRecDepth 7600
set_option maxHeartbeats 3000000

def nativeState (loader : Loader) (regs : Registers) (c : Completion) (s : State) : State :=
  closeReturn regs c (atClose loader regs s)

def ready (loader : Loader) (regs : Registers) (c : Completion) (s : State) : State :=
  if found s = closed then selected s else writeSentinel s (markSentinel s (nativeState loader regs c s))

def terminal (loader : Loader) (regs : Registers) (c : Completion) (s : State) : State :=
  exit s (clearStatus s (ready loader regs c s))

def pathTrace (loader : Loader) (regs : Registers) (c : Completion) (s : State) : List Observation :=
  if found s = closed then [] else
    [observe (selected s) instructions[9]!] ++ importTrace loader s ++ [closeEvent (atClose loader regs s)]
      ++ storeTrace s (nativeState loader regs c s)

def trace (loader : Loader) (regs : Registers) (c : Completion) (s : State) : List Observation :=
  prologueTrace s ++ branchTrace s ++ pathTrace loader regs c s ++
    [observe (ready loader regs c s) instructions[12]!] ++
    restoreTrace s (clearStatus s (ready loader regs c s))

theorem execute_path {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {regs : Registers} {c : Completion} {s : State} (entry : Entry loader owned table s) :
    Prefix s.pc (continuation s) loader regs c (selected s) (pathTrace loader regs c s) (ready loader regs c s) := by
  by_cases h : found s = closed
  · rw [pathTrace, ready, if_pos h, if_pos h]
    exact .empty _
  · rw [pathTrace, ready, if_neg h, if_neg h]
    have a := enterStub (regs := regs) (c := c) entry h
    have b := enterClose (regs := regs) (c := c) entry
    have d := closeNative (regs := regs) (c := c) entry
    have e := storeClosed (regs := regs) (c := c) entry
    exact ((a.append b).append d).append e

theorem readyRestoring {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : State} (entry : Entry loader owned table s) (regs : Registers) (c : Completion) :
    Restoring s (ready loader regs c s) := by
  unfold ready
  split
  · exact sentinelSlot entry
  · exact writeSentinel_restoring entry (returnedSlot entry regs c)

theorem readyPC (loader : Loader) (regs : Registers) (c : Completion) (s : State) :
    (ready loader regs c s).pc = sitePC s.pc 12 := by
  by_cases h : found s = closed
  · simp [ready, h, selected, choiceSite, State.setPC]
  · simp [ready, h, writeSentinel, State.setPC]

theorem execute {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : State} (entry : Entry loader owned table s) (regs : Registers) (c : Completion) :
    Returned s.pc (continuation s) loader regs c s (trace loader regs c s) (terminal loader regs c s) := by
  have a := prologue (regs := regs) (c := c) entry
  have b := selectDescriptor (regs := regs) (c := c) entry
  have d := execute_path (regs := regs) (c := c) entry
  have rest := readyRestoring entry regs c
  have e := zeroStatus (regs := regs) (c := c) entry rest (readyPC _ _ _ _)
  have f := restore (regs := regs) (c := c) (u := clearStatus s (ready loader regs c s)) entry
    (clearStatus_restoring rest) rfl
  exact ⟨((((a.append b).append d).append e).append f), rfl⟩

theorem trace_bound (loader : Loader) (regs : Registers) (c : Completion) (s : State) :
    (trace loader regs c s).length ≤ 31 := by
  by_cases h : found s = closed <;> cases mode : loader.binding <;>
    simp [trace, prologueTrace, branchTrace, pathTrace, importTrace, stubTrace, stubTraceFrom, helperTrace,
      commonTrace, storeTrace, restoreTrace, h, mode]

theorem terminalSlot {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : State} (entry : Entry loader owned table s) (regs : Registers) (c : Completion) :
    (terminal loader regs c s).mem.read64 (context s) = closed := by
  have same (u : State) : (exit s (clearStatus s u)).mem = u.mem := rfl
  unfold terminal
  rw [same]
  by_cases h : found s = closed
  · rw [ready, if_pos h]
    exact (savedSocket entry).trans h
  · rw [ready, if_neg h]
    exact read64_write64 _ _ _

theorem terminalStatus (loader : Loader) (regs : Registers) (c : Completion) (s : State) :
    (terminal loader regs c s).readReg64 .x0 = 0 := by
  have same (u : State) : (exit s (clearStatus s u)).readReg64 .x0 = 0 := rfl
  exact same _

theorem terminalFrame {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : State} (entry : Entry loader owned table s) (regs : Registers) (c : Completion) :
    Writes (tailRegions s) s.mem (terminal loader regs c s).mem := by
  have same (u : State) : (exit s (clearStatus s u)).mem = u.mem := rfl
  unfold terminal
  rw [same]
  exact (readyRestoring entry regs c).writes

end Discv5.ShellClose.ARM64.MacOS
