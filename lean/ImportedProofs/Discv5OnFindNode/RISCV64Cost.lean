import ImportedProofs.Discv5OnFindNode.RISCV64Rules
noncomputable section

namespace Discv5.OnFindNode.RISCV64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {n j : Nat} {q : Address}

open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open NodesSend (selectorAt)

variable {ds : List Nat} {ys : List Selector} {v : Word} {z : Item} {dist : Nat}

variable {c : Driver p base l i d code initial}

def Event.steps : Event → Nat
  | .body xs => xs.length
  | .field xs ys => xs.length + ys.length
  | .item xs ys => xs.length + ys.length
  | .distance xs ys => xs.length + ys.length
  | .measure xs ys => xs.length + (ys.map NodesPack.RISCV64.Event.steps).sum
  | .send xs ys => xs.length + (ys.map NodesPack.RISCV64.Event.steps).sum

def Allowance (c : Driver p base l i d code initial) : OnFindNode.Op → Nat → Prop
  | .body part, n => n = (localTrace base initial l i part).length
  | .field, n => n = (msg_fieldEvents base).length + Discv5.Requirements.MsgField.RISCV64.bound
  | (.item j _), n => n = (itemAddressTrace base (num j) (origin l i.query) ++ item_uintEvents base).length + 68
  | (.distance _), n => n = (localIdentityTrace base l.scratch.base ++ log_distanceEvents base).length + 315
  | .measure, n => ∃ u ns,
      List.Forall₂ (NodesPack.RISCV64.Allowance (childPC base .nodes_pack) c.measure u) (NodesPack.script 0 (measure l i)) ns ∧
      n = (nodes_packEvents base).length + ns.sum
  | .send, n => ∃ u ns,
      List.Forall₂ (NodesPack.RISCV64.Allowance (childPC base .nodes_pack) c.send u) (NodesPack.script 1 (response l i)) ns ∧
      n = (nodes_pack_4Events base).length + ns.sum

def Budget (c : Driver p base l i d code initial) (total : Nat) :=
  ∃ ks, List.Forall₂ (Allowance c) (route i) ks ∧ total ≤ ks.sum

theorem bounds {xs es} (run : Chain (Audit c) xs s es t) :
    ∃ ks, List.Forall₂ (Allowance c) xs ks ∧ (es.map Event.steps).sum ≤ ks.sum := by
  induction run with
  | nil => exact ⟨[],.nil,le_rfl⟩
  | cons one _ ih =>
    obtain ⟨ks,tail,le⟩ := ih
    cases one with
    | @body _ _ part _ =>
      exact ⟨(localTrace base initial l i part).length :: ks,.cons rfl tail,Nat.add_le_add (le_refl _) le⟩
    | @field _ u _ ys _ _ _ en run =>
      have bound := (links.field.termination _ _ _ en).2 _ _ run.1
      exact ⟨((msg_fieldEvents base).length + Discv5.Requirements.MsgField.RISCV64.bound) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @item _ u _ j z ys _ _ _ _ _ en run =>
      obtain ⟨_,_,_,bound,unique⟩ := links.item.termination _ _ _ en
      rw [← (unique _ _ run).2] at bound
      exact ⟨((itemAddressTrace base (num j) (origin l i.query) ++ item_uintEvents base).length + 68) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @distance _ u _ j ys _ _ _ en run =>
      obtain ⟨_,_,_,bound,unique⟩ := links.distance.termination _ _ _ en
      rw [← (unique _ _ run).2] at bound
      exact ⟨((localIdentityTrace base l.scratch.base ++ log_distanceEvents base).length + 315) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @measure _ u _ ys _ _ en run =>
      obtain ⟨ns,allow,bound⟩ := (links.pack.termination p (childPC base .nodes_pack) l d _ (borrow l code) c.measure u 0 en).2 _ _ run
      exact ⟨((nodes_packEvents base).length + ns.sum) :: ks,
        .cons ⟨u,ns,allow,rfl⟩ tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @send _ u _ ys _ _ _ en run =>
      obtain ⟨ns,allow,bound⟩ := (links.pack.termination p (childPC base .nodes_pack) l d _ (borrow l code) c.send u 1 en).2 _ _ run
      exact ⟨((nodes_pack_4Events base).length + ns.sum) :: ks,
        .cons ⟨u,ns,allow,rfl⟩ tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩

theorem Entry.bounded (h : Entry c) {es} (run : Execution c es t) :
    es.length ≤ 119995 ∧ Budget c (es.map Event.steps).sum :=
  ⟨run.length.trans_le (route_bound i h.origin.before.decoded.valid),bounds (h.complete.2 _ _ run).1⟩

end Discv5.OnFindNode.RISCV64
