import Proofs.Discv5ShellSendARM64MacOSABI
import Proofs.Discv5ShellSendARM64MacOSDisclosure

namespace Discv5.ShellSend.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (Segment Completed)

set_option maxRecDepth 7000

def Finished (env : Environment) (loader : Loader) (s t : State)
    (trace : List Observation) (effects : List SendEffect) : Prop :=
  ∃ phase, Replay env loader s.pc (continuation s) .idle s trace effects phase t ∧ t.pc = continuation s

inductive Prefix (env : Environment) (loader : Loader) (s : State) : List Observation → Prop where
  | caller {phase u before sent} :
      Replay env loader s.pc (continuation s) .idle s before sent phase u →
      Prefix env loader s before
  | child {phase u v before sent child} :
      Replay env loader s.pc (continuation s) .idle s before sent phase u →
      u.pc = childBase s.pc → u.pc ≠ continuation s →
      Segment .macos (childBase s.pc) (childReturn s.pc) u child v →
      Prefix env loader s (before ++ child.map Observation.child)

private theorem childLength {base stop s mid t before done}
    (first : Segment .macos base stop s before mid) (all : Completed .macos base stop s done t) :
    before.length ≤ done.length := by
  induction first generalizing t done with
  | nil => simp
  | next live inside fetch tail ih =>
    cases all with
    | returned stop => exact (inside stop).elim
    | next live inside fetched tail =>
      cases Option.some.inj (fetch.symm.trans fetched)
      exact Nat.succ_le_succ (ih tail)

theorem prefixBound {loader table socket act env s t trace effects other}
    (entry : Entry loader table socket act s) (portion : Prefix env loader s other)
    (finish : Finished env loader s t trace effects) : other.length ≤ trace.length := by
  obtain ⟨_, whole, returned⟩ := finish
  cases portion with
  | caller part =>
    obtain ⟨suffix, io, _, eq, _⟩ := part.remainder (distinctPC entry) whole returned
    rw [eq, List.length_append]
    omega
  | child part pc away child =>
    obtain ⟨suffix, io, rest, eq, _⟩ := part.remainder (distinctPC entry) whole returned
    rw [eq, List.length_append, List.length_append, List.length_map]
    have distinct := distinctPC entry
    cases rest with
    | done => exact (away returned).elim
    | step i _ _ here _ _ => exact (distinct.callerChild i (here.symm.trans pc)).elim
    | loaderStep region _ _ member inside _ _ => exact (distinct.childLoader region member (pc ▸ inside)).elim
    | child _ _ completed later =>
      have bound := childLength child completed
      simp only [List.length_append, List.length_map]
      omega
    | bind _ _ _ api _ _ => exact (distinct.childForeign _ (by simp) (pc.symm.trans api)).elim
    | send _ _ api _ _ _ _ => exact (distinct.childForeign _ (by simp) (pc.symm.trans api)).elim
    | errno _ _ api _ _ => exact (distinct.childForeign _ (by simp) (pc.symm.trans api)).elim

end Discv5.ShellSend.ARM64.MacOS
