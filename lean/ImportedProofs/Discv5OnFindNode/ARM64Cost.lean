import ImportedProofs.Discv5OnFindNode.ARM64Rules
namespace Discv5.OnFindNode.ARM64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {n j : Nat} {q : Address}

open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open NodesSend (selectorAt)

variable {ds : List Nat} {ys : List Selector} {v : Word} {z : Item} {dist : Nat}

variable {c : Driver l i d code initial}

def Event.steps : Event → Nat
  | .body xs => xs.length
  | .field xs ys => xs.length + ys.length
  | .item xs ys => xs.length + ys.length
  | .distance xs ys => xs.length + ys.length
  | .measure xs ys => xs.length + (ys.map NodesPack.ARM64.Event.steps).sum
  | .send xs ys => xs.length + (ys.map NodesPack.ARM64.Event.steps).sum

def Allowance (c : Driver l i d code initial) : OnFindNode.Op → Nat → Prop
  | .body part, n => n = (localTrace initial l i part).length
  | .field, n => n = (msg_fieldEvents initial.pc).length + Discv5.Requirements.MsgField.ARM64.bound
  | (.item j _), n => n = (itemAddressTrace initial.pc (location l i.query j+24#64) ++ item_uintEvents initial.pc).length + 51
  | (.distance _), n => n = (localIdentityTrace initial.pc (l.scratch.base+8#64) ++ log_distanceEvents initial.pc).length + 40
  | .measure, n => ∃ u ns,
      List.Forall₂ (NodesPack.ARM64.Allowance c.measure u) (NodesPack.script 0 (measure l i)) ns ∧
      n = (nodes_packEvents initial.pc).length + ns.sum
  | .send, n => ∃ u ns,
      List.Forall₂ (NodesPack.ARM64.Allowance c.send u) (NodesPack.script 1 (response l i)) ns ∧
      n = (nodes_pack_4Events initial.pc).length + ns.sum

def Budget (c : Driver l i d code initial) (total : Nat) :=
  ∃ ks, List.Forall₂ (Allowance c) (route i) ks ∧ total ≤ ks.sum

theorem bounds {xs es} (run : Chain (Audit c) xs s es t) :
    ∃ ks, List.Forall₂ (Allowance c) xs ks ∧ (es.map Event.steps).sum ≤ ks.sum := by
  induction run with
  | nil => exact ⟨[],.nil,le_rfl⟩
  | cons one _ ih =>
    obtain ⟨ks,tail,le⟩ := ih
    cases one with
    | @body _ _ part _ =>
      exact ⟨(localTrace initial l i part).length :: ks,.cons rfl tail,Nat.add_le_add (le_refl _) le⟩
    | @field _ u _ ys _ _ _ en run =>
      obtain ⟨_,_,done,_,bound⟩ := (links.field.termination _ _ en).1
      have eq := links.field.publicTrace _ _ _ _ _ _ _ _ en en
        ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ run done
      rw [← eq] at bound
      exact ⟨((msg_fieldEvents initial.pc).length + Discv5.Requirements.MsgField.ARM64.bound) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @item _ u _ j z ys _ _ _ _ _ en run =>
      obtain ⟨_,_,done,bound,_⟩ := links.item.termination _ en
      have eq := links.item.publicTrace _ _ _ _ _ _ en en
        ⟨rfl,rfl,rfl,rfl,rfl,fun _ => rfl,fun _ _ => rfl,fun _ => ⟨rfl,rfl⟩⟩ run done
      rw [← eq] at bound
      exact ⟨((itemAddressTrace initial.pc (location l i.query j+24#64) ++ item_uintEvents initial.pc).length + 51) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @distance _ u _ j ys _ _ _ en run =>
      obtain ⟨_,_,done,bound,_⟩ := links.distance.termination _ en
      have eq := links.distance.publicTrace _ _ _ _ _ _ en en
        ⟨rfl,rfl,rfl,rfl,rfl,fun _ _ => ⟨rfl,rfl⟩⟩ run done
      rw [← eq] at bound
      exact ⟨((localIdentityTrace initial.pc (l.scratch.base+8#64) ++ log_distanceEvents initial.pc).length + 40) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @measure _ u _ ys _ _ en run =>
      obtain ⟨ns,allow,bound⟩ := (links.pack.termination l d _ (borrow l code) c.measure u 0 en).2 _ _ run
      exact ⟨((nodes_packEvents initial.pc).length + ns.sum) :: ks,
        .cons ⟨u,ns,allow,rfl⟩ tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @send _ u _ ys _ _ _ en run =>
      obtain ⟨ns,allow,bound⟩ := (links.pack.termination l d _ (borrow l code) c.send u 1 en).2 _ _ run
      exact ⟨((nodes_pack_4Events initial.pc).length + ns.sum) :: ks,
        .cons ⟨u,ns,allow,rfl⟩ tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩

theorem Entry.bounded (h : Entry c) {es} (run : Execution c es t) :
    es.length ≤ 119995 ∧ Budget c (es.map Event.steps).sum :=
  ⟨run.length.trans_le (route_bound i h.origin.before.decoded.valid),bounds (h.complete.2 _ _ run).1⟩

end Discv5.OnFindNode.ARM64
