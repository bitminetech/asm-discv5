import ImportedProofs.Discv5NodesPack.RISCV64Settle

noncomputable section

namespace Discv5.NodesPack.RISCV64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}


open PacketEncode.RISCV64 (fixedRegs)

variable {n k : Nat} {j : SiteIndex} {R : Request} {I : Input}
variable {c : Driver p l code R I}

def Event.steps : Event → Nat
  | .body xs => xs.length
  | .inspect xs ys zs => xs.length + ys.length + zs.length
  | .send xs e => xs.length + e.steps

/-- Charge the wrapper at its exact length, and each child at its own
    verified instruction bound, including all nested calls. -/
def Allowance (base : Address) (c : Driver p l code R I) (initial : Machine) : NodesPack.Op → Nat → Prop
  | .localOps part, k => k = (localTrace base initial part).length
  | .read j _ accept, k => k =
      (recordTrace base l j).length + Discv5.Requirements.ResultRecord.RISCV64.bound + (continueTrace base accept).length
  | .emit n g, k => ∃ u cost, NodesSend.RISCV64.Entry (childPC base .send) g (c n) u ∧
      u.regs.get? .PC = some (childPC base .send) ∧ stackPointer u = level l ∧
      NodesSend.RISCV64.Budget (childPC base .send) g (c n) u cost ∧ k = (emitTrace base).length + cost

def Budget (base : Address) (c : Driver p l code R I) (initial : Machine) (flag : Word) (total : Nat) :=
  ∃ ks, List.Forall₂ (Allowance base c initial) (script flag R) ks ∧ total ≤ ks.sum

theorem bounds {xs es} (run : Chain (Audit base c initial) xs s es t) :
    ∃ ks, List.Forall₂ (Allowance base c initial) xs ks ∧ (es.map Event.steps).sum ≤ ks.sum := by
  induction run with
  | nil => exact ⟨[],.nil,le_rfl⟩
  | cons one _ ih =>
    obtain ⟨ks,tail,le⟩ := ih
    cases one with
    | @body _ _ part _ =>
      exact ⟨(localTrace base initial part).length :: ks,.cons rfl tail,Nat.add_le_add (le_refl _) le⟩
    | @inspect _ u v _ j _ ok ys _ _ _ en _ _ _ body =>
      have bound := (links.record.termination (view p u) u en).2 v ys body.1
      exact ⟨((recordTrace base l j).length + Discv5.Requirements.ResultRecord.RISCV64.bound +
        (continueTrace base ok).length) :: ks,.cons rfl tail,
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (le_refl _) bound) (le_refl _)) le⟩
    | @send _ u _ n g ys _ en target frame body =>
      have child := (links.send.termination p (childPC base .send) l (feed I R n) g (loan l code) (c n) u en).2 _ _ body
      exact ⟨((emitTrace base).length + ys.steps) :: ks,
        .cons ⟨u,ys.steps,en,target,frame,child,rfl⟩ tail,Nat.add_le_add (le_refl _) le⟩

theorem Entry.bounded (h : Entry base c initial flag) {es} (run : Execution base c initial flag es t) :
    Budget base c initial flag (es.map Event.steps).sum :=
  bounds (h.complete.2 _ _ run).1

end Discv5.NodesPack.RISCV64
