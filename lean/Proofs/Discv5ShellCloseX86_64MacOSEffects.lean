import Proofs.Discv5ShellCloseX86_64MacOSResult

namespace Discv5.ShellClose.X86_64.MacOS

open X86 Discv5.Baseline
open Discv5.ShellClose.Linux (Socket DescriptorTable closed slot release replace detach_keeps_peer)
open Discv5.ShellClose.MacOS (Completion Close Binding contextBorrow reference detach_commutes complete_keeps_reuse)

set_option maxRecDepth 7500
set_option maxHeartbeats 3000000

theorem table_match {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) (regs : Registers) (c : Completion) :
    nativeTable table (trace loader regs c s) = (reference table owned).table := by
  rw [nativeTable, observations (regs := regs) (c := c) entry]
  cases owned <;> rfl

theorem delivered {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) (regs : Registers) (c : Completion) :
    Delivered owned table c (trace loader regs c s) := by
  cases owned with
  | none => exact ⟨observations (regs := regs) (c := c) entry, rfl, rfl⟩
  | some socket =>
    rw [Delivered, table_match entry, show (reference table (some socket)).table = release table socket from rfl]
    have facts := closeFacts entry regs
    have fd := facts.2.2.2.1.trans (fd32 entry.owns)
    obtain ⟨_, issued, detached, completed, _⟩ := close_causal (c := c) entry facts.2.2.2.2 fd
    exact ⟨observations (regs := regs) (c := c) entry, issued, detached, completed, rfl, fun _ => rfl⟩

theorem descriptor_prefix {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} {before after : List Observation} (entry : Entry g loader owned table s)
    (regs : Registers) (c : Completion) (split : before ++ after = trace loader regs c s)
    (fd : Val) (value : Option Nat) : PeerDescriptorOrder owned table c before fd value := by
  have events := congrArg (List.filterMap finds) split
  rw [List.filterMap_append, observations (regs := regs) (c := c) entry] at events
  cases owned with
  | none =>
    have empty := (List.append_eq_nil_iff.mp events).1
    simp [PeerDescriptorOrder, nativeTable, empty]
  | some socket =>
    unfold PeerDescriptorOrder
    cases head : before.filterMap finds with
    | nil =>
      simp only [List.isEmpty_nil, if_true]
      intro permitted
      exact ⟨detach_keeps_peer table socket fd value permitted entry.owns,
        detach_commutes table socket fd value permitted⟩
    | cons call tail =>
      rw [head] at events
      have only : call = socket.fd ∧ tail = [] := by
        have one : call :: (tail ++ List.filterMap finds after) = [socket.fd] := events
        exact ⟨(List.cons.inj one).1, (List.append_eq_nil_iff.mp (List.cons.inj one).2).1⟩
      obtain ⟨rfl, rfl⟩ := only
      have detached : nativeTable table before = release table socket := by
        unfold nativeTable
        rw [head]
        rfl
      simp only [List.isEmpty_cons, Bool.false_eq_true, if_false, detached]
      exact fun allowed => complete_keeps_reuse table socket fd value allowed c

end Discv5.ShellClose.X86_64.MacOS
