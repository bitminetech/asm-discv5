import Proofs.Discv5ShellCloseX86_64MacOSABI
import Proofs.Discv5ShellCloseX86_64MacOSConcurrent
import Proofs.Discv5ShellCloseX86_64MacOSLoader

namespace Discv5.ShellClose.X86_64.MacOS

open X86 Discv5.Baseline
open Discv5.ShellClose.Linux (Socket DescriptorTable)
open Discv5.ShellClose.MacOS (Completion)
open Discv5.Bucket.X86_64 (spillRegister)

private theorem exactRun {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {regs : Registers} {c : Completion} {s t : Cpu} {events : List Observation}
    (entry : Entry g loader owned table s) (run : Returned s.rip (continuation s) loader regs c s events t) :
    t = terminal loader regs c s ∧ events = trace loader regs c s :=
  let same := Returned.unique entry run (execute entry)
  ⟨same.2, same.1⟩

private theorem sameTrace {g h : Grants} {loader other : Loader} {owned peer : Option Socket}
    {table peerTable : DescriptorTable} {regs peerRegs : Registers} {c d : Completion} {s u : Cpu}
    (entry : Entry g loader owned table s) (entryPeer : Entry h other peer peerTable u)
    (same : SamePublic loader other s u) :
    trace loader regs c s = trace other peerRegs d u := by
  obtain ⟨rfl, base, stack, ctx, _, socket⟩ := same
  have addr : s.regs.rdi = u.regs.rdi := congrArg Region.base ctx
  rw [trace_public entry, trace_public entryPeer, base, stack, addr, show found s = found u from socket]

private theorem returnsZero {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) (regs : Registers) (c : Completion) :
    (terminal loader regs c s).regs.rax = 0 :=
  let facts := readyFacts entry regs c
  terminal_zero s _ facts.2.2.1 facts.2.2.2 facts.1

theorem prove : Equal requirements where
  reference := by
    intro g loader owned table regs c s t events entry returned
    obtain ⟨rfl,rfl⟩ := exactRun entry returned
    exact ⟨returnsZero entry regs c, terminal_slot entry regs c, table_match entry regs c⟩
  abi := by
    intro g loader owned table regs c s t events entry returned
    obtain ⟨rfl,rfl⟩ := exactRun entry returned
    have ambient := (execute (regs := regs) (c := c) entry).1.ambient
    refine ⟨rfl, ?_, ambient.2.2.1, ambient.2.2.2⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · exact restored_register entry regs c (k := 0) (by decide)
    · exact restored_register entry regs c (k := 1) (by decide)
    · exact restored_register entry regs c (k := 2) (by decide)
    · exact restored_register entry regs c (k := 3) (by decide)
    · exact restored_register entry regs c (k := 4) (by decide)
    · exact restored_register entry regs c (k := 5) (by decide)
  memorySafety := by
    intro g loader owned table regs c s t events entry returned
    obtain ⟨rfl,rfl⟩ := exactRun entry returned
    refine ⟨fun e mem => grants_trace entry mem, ?_⟩
    have facts := readyFacts entry regs c
    unfold terminal
    rw [terminal_mem _ _ facts.2.2.1 facts.2.2.2 facts.1]
    exact facts.2.1
  termination := by
    intro g loader owned table regs c s entry
    exact ⟨terminal loader regs c s, trace loader regs c s, execute entry, trace_bound _ _ _ _, fun _ _ => exactRun entry⟩
  concurrency := concurrency_proof
  publicTrace := by
    intro g loader h other owned peer table peerTable regs peerRegs c d s u t v events observed entry entryPeer same left right
    rw [(exactRun entry left).2, (exactRun entryPeer right).2]
    exact sameTrace entry entryPeer same
  disclosure := by
    intro g loader h other owned peer table peerTable regs peerRegs c d s u t v events observed entry entryPeer _ left right
    rw [(exactRun entry left).1, (exactRun entryPeer right).1, returnsZero entry, returnsZero entryPeer]
  timing := by
    intro cost g loader h other owned peer table peerTable regs peerRegs c d s u t v events observed entry entryPeer same left right
    rw [(exactRun entry left).2, (exactRun entryPeer right).2, sameTrace entry entryPeer same]
  effects := by
    intro g loader owned table regs c s t events entry returned
    obtain ⟨rfl,rfl⟩ := exactRun entry returned
    have ambient := (execute (regs := regs) (c := c) entry).1.ambient
    exact ⟨delivered entry regs c, fun _ => rfl, ambient.1, ambient.2.1⟩

end Discv5.ShellClose.X86_64.MacOS
