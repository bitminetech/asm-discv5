import Proofs.Discv5ShellCloseARM64MacOSBinder

namespace Discv5.ShellClose.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ShellClose.Linux (Socket DescriptorTable closed slot release)
open Discv5.ShellClose.MacOS (Binding Completion Close contextBorrow)
open Discv5.ShellNow.ARM64.System (sitePC saved)

set_option maxRecDepth 7000
set_option maxHeartbeats 2200000

def atClose (loader : Loader) (regs : Registers) (s : State) : State :=
  match loader.binding with
  | .resolved => afterStub loader s
  | .unresolved => bindReturn s.pc loader.closeAPI regs (atBinder loader s)

def importTrace (loader : Loader) (s : State) : List Observation :=
  stubTrace loader s ++ match loader.binding with
  | .resolved => []
  | .unresolved => helperTrace loader s ++ commonTrace loader s ++ [bindEvent s.pc (atBinder loader s)]

theorem enterClose {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {regs : Registers} {c : Completion} {s : State} (entry : Entry loader owned table s) :
    Prefix s.pc (continuation s) loader regs c (atStub s) (importTrace loader s) (atClose loader regs s) := by
  have stub := executeStub (regs := regs) (c := c) entry
  cases mode : loader.binding with
  | resolved => simpa only [atClose, importTrace, mode, List.append_nil] using stub
  | unresolved =>
    have reached : afterStub loader s = helperEntry loader s := by
      have collapse (u : State) (a b : Address) : (u.setPC a).setPC b = u.setPC b := rfl
      unfold helperEntry afterStub afterStubFrom
      rw [collapse]
      have target : lazyTarget loader s = helperPC s.pc := by simp [lazyTarget, mode, Binding.address]
      exact congrArg ((stubPointer loader s).setPC) target
    rw [reached] at stub
    have helpers := (executeHelper (regs := regs) (c := c) entry).append
      ((executeCommon (regs := regs) (c := c) entry).append (binderReturns entry mode))
    simpa only [atClose, importTrace, mode, List.append_assoc] using stub.append helpers

private theorem bind_preserves_link (base api : Address) (s : State) (regs : Registers) :
    (bindReturn base api regs s).readReg64 .lr = s.readReg64 .lr := rfl

private theorem stub_preserves_link (loader : Loader) (s u : State) :
    (afterStubFrom loader s u).readReg64 .lr = u.readReg64 .lr := rfl

private theorem resolvedLink (loader : Loader) (s : State) :
    (afterStub loader s).readReg64 .lr = resume s.pc :=
  (stub_preserves_link loader s (atStub s)).trans (show (atStub s).readReg64 .lr = _ from rfl)

theorem atCloseLink {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {regs : Registers} {s : State} (entry : Entry loader owned table s) :
    (atClose loader regs s).readReg64 .lr = resume s.pc := by
  cases mode : loader.binding with
  | resolved =>
    rw [atClose, mode]
    exact resolvedLink loader s
  | unresolved =>
    rw [atClose, mode]
    exact (bind_preserves_link s.pc loader.closeAPI (atBinder loader s) regs).trans
      (helper_arguments entry mode).1

theorem closePC (loader : Loader) (regs : Registers) (s : State) :
    (atClose loader regs s).pc = loader.closeAPI := by
  cases mode : loader.binding with
  | resolved => simp only [atClose, mode]; unfold afterStub afterStubFrom lazyTarget; rw [mode]; rfl
  | unresolved => simp only [atClose, mode]; rfl

theorem closeNative {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {regs : Registers} {c : Completion} {s : State} (entry : Entry loader owned table s) :
    Prefix s.pc (continuation s) loader regs c (atClose loader regs s)
      [closeEvent (atClose loader regs s)] (closeReturn regs c (atClose loader regs s)) := by
  have outside : loader.closeAPI ≠ continuation s := by
    have apart := entry.separateReturns
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at apart
    exact Ne.symm apart.1.1
  have live : (atClose loader regs s).status = .Running := by
    cases mode : loader.binding <;> simp only [atClose, mode] <;> exact entry.running
  exact .next (.close live (closePC _ _ _ ▸ outside) (closePC _ _ _) (atCloseLink entry)) (.empty _)

theorem closeDescriptor (loader : Loader) (regs : Registers) (s : State) :
    (atClose loader regs s).readReg64 .x0 = found s := by
  cases mode : loader.binding <;> simp only [atClose, mode] <;> rfl

theorem close_causal {loader : Loader} {socket : Socket} {table : DescriptorTable}
    {regs : Registers} {c : Completion} {s : State} (entry : Entry loader (some socket) table s) :
    closeEvent (atClose loader regs s) = ⟨loader.closeAPI, none, [], [], some (.close socket.fd)⟩ ∧
    Close .idle table (.issued socket) table ∧
    Close (.issued socket) table (.detached socket) (release table socket) ∧
    Close (.detached socket) (release table socket) (.returned socket c) (release table socket) ∧
    contextBorrow (.issued socket) = [] ∧ contextBorrow (.detached socket) = [] ∧
    contextBorrow (.returned socket c) = [] := by
  refine ⟨?_, .issue _ _ entry.owns, .detach _ _ entry.owns, .complete _ _ _ ?_, rfl, rfl, rfl⟩
  · unfold closeEvent
    rw [closePC, closeDescriptor]
    exact congrArg (fun fd => (⟨loader.closeAPI, none, [], [], some (.close fd)⟩ : Observation)) entry.descriptor
  · simp [release]

end Discv5.ShellClose.ARM64.MacOS
