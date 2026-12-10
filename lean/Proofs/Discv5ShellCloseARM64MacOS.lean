import Proofs.Discv5ShellCloseARM64MacOSLoader

namespace Discv5.ShellClose.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ShellClose.Linux (Socket DescriptorTable)
open Discv5.ShellClose.MacOS (Completion)

private theorem exactRun {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {regs : Registers} {c : Completion} {s t : State} {events : List Observation}
    (entry : Entry loader owned table s) (run : Returned s.pc (continuation s) loader regs c s events t) :
    events = trace loader regs c s ∧ t = terminal loader regs c s :=
  run.unique entry (execute entry regs c)

private theorem sameTrace {loader other : Loader} {owned peer : Option Socket} {table peerTable : DescriptorTable}
    {regs peerRegs : Registers} {c d : Completion} {s u : State}
    (entry : Entry loader owned table s) (entryPeer : Entry other peer peerTable u)
    (same : SamePublic loader other s u) : trace loader regs c s = trace other peerRegs d u := by
  obtain ⟨rfl, base, stack, ctx, _, socket⟩ := same
  rw [trace_public entry, trace_public entryPeer, base, stack, ctx, show found s = found u from socket]

theorem prove : Equal requirements where
  reference := by
    intro loader owned table regs c s t events entry returned
    obtain ⟨rfl,rfl⟩ := exactRun entry returned
    exact ⟨terminalStatus loader regs c s, terminalSlot entry regs c, table_match entry regs c⟩
  abi := by
    intro loader owned table regs c s t events entry returned
    rw [(exactRun entry returned).2]
    exact terminalABI entry regs c
  memorySafety := by
    intro loader owned table regs c s t events entry returned
    obtain ⟨rfl,rfl⟩ := exactRun entry returned
    exact ⟨grants entry regs c, (terminalFrame entry regs c).1, (terminalFrame entry regs c).2.1⟩
  termination := by
    intro loader owned table regs c s entry
    refine ⟨terminal loader regs c s, trace loader regs c s, execute entry regs c, trace_bound _ _ _ _, ?_⟩
    intro u events run
    exact (exactRun entry run).symm
  concurrency := by
    intro loader owned table regs c s mid t before after entry earlier suffix
    have split := (exactRun entry ⟨earlier.append suffix.1, suffix.2⟩).1
    have allowed e (h : e ∈ before ++ after) :
        Granted s e ∧ ∀ i, e.instruction = some i → i ∈ allInstructions := by
      rw [split] at h
      exact ⟨grants entry regs c e h, traceInstruction entry regs c e h⟩
    refine ⟨?_, descriptor_prefix entry regs c split⟩
    intro a byte peer
    refine ⟨earlier.commute peer byte (fun e h => allowed e (List.mem_append_left _ h)), ?_, suffix.2⟩
    exact suffix.1.commute peer byte (fun e h => allowed e (List.mem_append_right _ h))
  publicTrace := by
    intro loader other owned peer table peerTable regs peerRegs c d s u t v events observed entry entryPeer same left right
    rw [(exactRun entry left).1, (exactRun entryPeer right).1]
    exact sameTrace entry entryPeer same
  disclosure := by
    intro loader other owned peer table peerTable regs peerRegs c d s u t v events observed entry entryPeer _ left right
    rw [(exactRun entry left).2, (exactRun entryPeer right).2, terminalStatus, terminalStatus]
  timing := by
    intro cost loader other owned peer table peerTable regs peerRegs c d s u t v events observed entry entryPeer same left right
    rw [(exactRun entry left).1, (exactRun entryPeer right).1, sameTrace entry entryPeer same]
  effects := by
    intro loader owned table regs c s t events entry returned
    obtain ⟨rfl,rfl⟩ := exactRun entry returned
    exact ⟨delivered entry regs c, fun _ => rfl, terminalThread loader regs c s⟩

end Discv5.ShellClose.ARM64.MacOS
