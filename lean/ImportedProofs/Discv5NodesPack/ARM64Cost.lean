import ImportedProofs.Discv5NodesPack.ARM64Settle

namespace Discv5.NodesPack.ARM64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}


open PacketEncode.ARM64 (fixedRegs)

variable {n k : Nat} {j : Site} {R : Request} {I : Input}
variable {c : Driver l code R I}

def Event.steps : Event → Nat
  | .body xs => xs.length
  | .inspect xs ys zs => xs.length + ys.length + zs.length
  | .send xs e => xs.length + e.steps

/-- Charge the wrapper at its exact length, and each child at its own
    verified instruction bound, including all nested calls. -/
def Allowance (c : Driver l code R I) (initial : State) : NodesPack.Op → Nat → Prop
  | .localOps part, k => k = (localTrace initial part).length
  | .read j _ accept, k => k =
      (recordTrace initial l j).length + Discv5.Requirements.ResultRecord.ARM64.bound + (continueTrace initial accept).length
  | .emit n g, k => ∃ u cost, NodesSend.ARM64.Entry g (c n) u ∧
      u.pc = childPC initial.pc .send ∧ u.sp = level l ∧
      NodesSend.ARM64.Budget g (c n) u cost ∧ k = (emitTrace initial).length + cost

def Budget (c : Driver l code R I) (initial : State) (flag : Word) (total : Nat) :=
  ∃ ks, List.Forall₂ (Allowance c initial) (script flag R) ks ∧ total ≤ ks.sum

theorem bounds {xs es} (run : Chain (Audit c initial) xs s es t) :
    ∃ ks, List.Forall₂ (Allowance c initial) xs ks ∧ (es.map Event.steps).sum ≤ ks.sum := by
  induction run with
  | nil => exact ⟨[],.nil,le_rfl⟩
  | cons one _ ih =>
    obtain ⟨ks,tail,le⟩ := ih
    cases one with
    | @body _ _ part _ =>
      exact ⟨(localTrace initial part).length :: ks,.cons rfl tail,Nat.add_le_add (le_refl _) le⟩
    | @inspect _ u v _ j _ ok ys _ _ _ en _ _ _ body =>
      obtain ⟨z,zs,exampleRun,_,bound⟩ := (links.record.termination u en).1
      have eq := links.record.publicTrace u u v z ys zs en en
        ⟨rfl,rfl,rfl,fun _ => ⟨rfl,rfl⟩⟩ body exampleRun
      rw [← eq] at bound
      exact ⟨((recordTrace initial l j).length + Discv5.Requirements.ResultRecord.ARM64.bound +
        (continueTrace initial ok).length) :: ks,.cons rfl tail,
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (le_refl _) bound) (le_refl _)) le⟩
    | @send _ u _ n g ys _ en target frame body =>
      have child := (links.send.termination l (feed I R n) g (loan l code) (c n) u en).2 _ _ body
      exact ⟨((emitTrace initial).length + ys.steps) :: ks,
        .cons ⟨u,ys.steps,en,target,frame,child,rfl⟩ tail,Nat.add_le_add (le_refl _) le⟩

theorem Entry.bounded (h : Entry c initial flag) {es} (run : Execution c initial flag es t) :
    Budget c initial flag (es.map Event.steps).sum :=
  bounds (h.complete.2 _ _ run).1

end Discv5.NodesPack.ARM64
