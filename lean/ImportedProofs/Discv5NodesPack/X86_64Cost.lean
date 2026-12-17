import ImportedProofs.Discv5NodesPack.X86_64Settle

namespace Discv5.NodesPack.X86_64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}


open PacketEncode.X86_64 (fixedRegs)

variable {n k : Nat} {j : Site} {R : Request} {I : Input}
variable {auth : MsgFinish.X86_64.Authority}
variable {c : Driver l code R I}

def Event.steps : Event → Nat
  | .body xs => xs.length
  | .inspect xs ys zs => xs.length + ys.length + zs.length
  | .send xs e => xs.length + e.steps

/-- Charge the wrapper at its exact length, and each child at its own
    verified instruction bound, including all nested calls. -/
def Allowance (auth : MsgFinish.X86_64.Authority) (c : Driver l code R I) (initial : Cpu) : NodesPack.Op → Nat → Prop
  | .localOps part, k => k = (localTrace initial part).length
  | .read j _ accept, k => k =
      (recordTrace initial l j).length + Discv5.Requirements.ResultRecord.X86_64.bound + (continueTrace initial accept).length
  | .emit n g, k => ∃ u cost, NodesSend.X86_64.Entry auth g (c n) u ∧
      u.rip = childPC initial.rip .send ∧ u.regs.rsp = level l ∧
      NodesSend.X86_64.Budget g (c n) u cost ∧ k = (emitTrace initial).length + cost

def Budget (auth : MsgFinish.X86_64.Authority) (c : Driver l code R I) (initial : Cpu) (flag : Word) (total : Nat) :=
  ∃ ks, List.Forall₂ (Allowance auth c initial) (script flag R) ks ∧ total ≤ ks.sum

theorem bounds {xs es} (run : Chain (Audit auth c initial) xs s es t) :
    ∃ ks, List.Forall₂ (Allowance auth c initial) xs ks ∧ (es.map Event.steps).sum ≤ ks.sum := by
  induction run with
  | nil => exact ⟨[],.nil,le_rfl⟩
  | cons one _ ih =>
    obtain ⟨ks,tail,le⟩ := ih
    cases one with
    | @body _ _ part _ =>
      exact ⟨(localTrace initial part).length :: ks,.cons rfl tail,Nat.add_le_add (le_refl _) le⟩
    | @inspect _ u v _ j _ ok ys _ _ _ en _ _ _ body =>
      have bound := (links.record.termination (NodesSend.X86_64.recordAuthority auth) u en).2 v ys body.1
      exact ⟨((recordTrace initial l j).length + Discv5.Requirements.ResultRecord.X86_64.bound +
        (continueTrace initial ok).length) :: ks,.cons rfl tail,
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (le_refl _) bound) (le_refl _)) le⟩
    | @send _ u _ n g ys _ en target frame body =>
      have child := (links.send.termination auth l (feed I R n) g (loan l code) (c n) u en).2 _ _ body
      exact ⟨((emitTrace initial).length + ys.steps) :: ks,
        .cons ⟨u,ys.steps,en,target,frame,child,rfl⟩ tail,Nat.add_le_add (le_refl _) le⟩

theorem Entry.bounded (h : Entry auth c initial flag) {es} (run : Execution c initial flag es t) :
    Budget auth c initial flag (es.map Event.steps).sum :=
  bounds (h.complete.2 _ _ run).1

end Discv5.NodesPack.X86_64
