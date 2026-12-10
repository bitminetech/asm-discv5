import Proofs.Discv5ShellCloseARM64MacOSPublic

namespace Discv5.ShellClose.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ShellClose.Linux (Socket DescriptorTable closed slot release replace detach_keeps_peer)
open Discv5.ShellClose.MacOS (Completion Close Binding contextBorrow reference detach_commutes complete_keeps_reuse)

set_option maxRecDepth 7500
set_option maxHeartbeats 3000000

private theorem socketNotClosed (socket : Socket) (good : socket.fd.toNat < 2^31) :
    socket.fd ≠ closed := by
  intro h
  rw [h, show closed.toNat = 18446744073709551615 by decide] at good
  omega

theorem close_trace {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : State} (entry : Entry loader owned table s) (regs : Registers) (c : Completion) :
    (trace loader regs c s).filterMap finds = (owned.toList.map Socket.fd) := by
  rw [trace_public entry regs c, show found s = slot owned from entry.descriptor]
  unfold publicTrace publicPath
  cases owned with
  | none =>
    rw [show slot none = closed from rfl, if_pos rfl]
    rfl
  | some socket =>
    rw [show slot (some socket) = socket.fd from rfl, if_neg (socketNotClosed socket entry.owns.1)]
    cases loader.binding <;> rfl

theorem table_match {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : State} (entry : Entry loader owned table s) (regs : Registers) (c : Completion) :
    nativeTable table (trace loader regs c s) = (reference table owned).table := by
  rw [nativeTable, close_trace entry]
  cases owned <;> rfl

theorem delivered {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : State} (entry : Entry loader owned table s) (regs : Registers) (c : Completion) :
    Delivered owned table c (trace loader regs c s) := by
  cases owned with
  | none => exact ⟨close_trace entry regs c, rfl, rfl⟩
  | some socket =>
    rw [Delivered, table_match entry, show (reference table (some socket)).table = release table socket from rfl]
    obtain ⟨_, issued, detached, completed, _⟩ := close_causal (regs := regs) (c := c) entry
    exact ⟨close_trace entry regs c, issued, detached, completed, rfl, fun _ => rfl⟩

theorem descriptor_prefix {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : State} {before after : List Observation} (entry : Entry loader owned table s)
    (regs : Registers) (c : Completion) (split : before ++ after = trace loader regs c s)
    (fd : Address) (value : Option Nat) : PeerDescriptorOrder owned table c before fd value := by
  have events := congrArg (List.filterMap finds) split
  rw [List.filterMap_append, close_trace entry] at events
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

theorem terminalThread (loader : Loader) (regs : Registers) (c : Completion) (s : State) :
    (terminal loader regs c s).tpidrEl0 = s.tpidrEl0 ∧ (terminal loader regs c s).symtab = s.symtab := by
  unfold terminal ready
  split
  · exact ⟨rfl,rfl⟩
  · cases mode : loader.binding <;> simp only [nativeState, atClose, mode] <;> exact ⟨rfl,rfl⟩

end Discv5.ShellClose.ARM64.MacOS
