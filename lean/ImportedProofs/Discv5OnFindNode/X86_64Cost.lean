import ImportedProofs.Discv5OnFindNode.X86_64Rules
namespace Discv5.OnFindNode.X86_64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open NodesSend (selectorAt)

variable {ds : List Nat} {ys : List Selector} {v : Word} {z : Item} {dist : Nat}
variable {auth : MsgFinish.X86_64.Authority}

variable {c : Driver l i d code initial}

def Event.steps : Event → Nat
  | .body xs => xs.length
  | .field xs ys => xs.length + ys.length
  | .item xs ys => xs.length + ys.length
  | .distance xs ys => xs.length + ys.length
  | .measure xs ys => xs.length + (ys.map NodesPack.X86_64.Event.steps).sum
  | .send xs ys => xs.length + (ys.map NodesPack.X86_64.Event.steps).sum

def Allowance (auth : MsgFinish.X86_64.Authority) (c : Driver l i d code initial) : OnFindNode.Op → Nat → Prop
  | .body part, n => n = (localTrace initial l i part).length
  | .field, n => n = (msg_fieldEvents initial.rip (top l)).length + Discv5.Requirements.MsgField.X86_64.bound
  | (.item j _), n => n = (itemAddressTrace initial.rip (location l i.query j+24#64) ++ item_uintEvents initial.rip (top l)).length + 65
  | (.distance _), n => n = (localIdentityTrace initial.rip (l.scratch.base+8#64) ++ log_distanceEvents initial.rip (top l)).length + 40
  | .measure, n => ∃ u ns,
      List.Forall₂ (NodesPack.X86_64.Allowance auth c.measure u) (NodesPack.script 0 (measure l i)) ns ∧
      n = (nodes_packEvents initial.rip (top l)).length + ns.sum
  | .send, n => ∃ u ns,
      List.Forall₂ (NodesPack.X86_64.Allowance auth c.send u) (NodesPack.script 1 (response l i)) ns ∧
      n = (nodes_pack_4Events initial.rip (top l)).length + ns.sum

def Budget (auth : MsgFinish.X86_64.Authority) (c : Driver l i d code initial) (total : Nat) :=
  ∃ ks, List.Forall₂ (Allowance auth c) (route i) ks ∧ total ≤ ks.sum

theorem bounds {xs es} (run : Chain (Audit auth c) xs s es t) :
    ∃ ks, List.Forall₂ (Allowance auth c) xs ks ∧ (es.map Event.steps).sum ≤ ks.sum := by
  induction run with
  | nil => exact ⟨[],.nil,le_rfl⟩
  | cons one _ ih =>
    obtain ⟨ks,tail,le⟩ := ih
    cases one with
    | @body _ _ part _ =>
      exact ⟨(localTrace initial l i part).length :: ks,.cons rfl tail,Nat.add_le_add (le_refl _) le⟩
    | @field _ u _ ys _ _ _ en run =>
      have bound := (links.field.termination _ _ _ en).2 _ _ run.1
      exact ⟨((msg_fieldEvents initial.rip (top l)).length + Discv5.Requirements.MsgField.X86_64.bound) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @item _ u _ j z ys _ _ _ _ _ en run =>
      obtain ⟨_,_,_,bound,unique⟩ := links.item.termination _ _ en
      rw [← (unique _ _ run).2] at bound
      exact ⟨((itemAddressTrace initial.rip (location l i.query j+24#64) ++ item_uintEvents initial.rip (top l)).length + 65) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @distance _ u _ j ys _ _ _ en run =>
      obtain ⟨_,_,_,bound,unique⟩ := links.distance.termination _ _ en
      rw [← (unique _ _ run).2] at bound
      exact ⟨((localIdentityTrace initial.rip (l.scratch.base+8#64) ++ log_distanceEvents initial.rip (top l)).length + 40) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @measure _ u _ ys _ _ en run =>
      obtain ⟨ns,allow,bound⟩ := (links.pack.termination auth l d _ (borrow l code) c.measure u 0 en).2 _ _ run
      exact ⟨((nodes_packEvents initial.rip (top l)).length + ns.sum) :: ks,
        .cons ⟨u,ns,allow,rfl⟩ tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @send _ u _ ys _ _ _ en run =>
      obtain ⟨ns,allow,bound⟩ := (links.pack.termination auth l d _ (borrow l code) c.send u 1 en).2 _ _ run
      exact ⟨((nodes_pack_4Events initial.rip (top l)).length + ns.sum) :: ks,
        .cons ⟨u,ns,allow,rfl⟩ tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩

theorem Entry.bounded (h : Entry auth c) {es} (run : Execution c es t) :
    es.length ≤ 119995 ∧ Budget auth c (es.map Event.steps).sum :=
  ⟨run.length.trans_le (route_bound i h.origin.before.decoded.valid),bounds (h.complete.2 _ _ run).1⟩

end Discv5.OnFindNode.X86_64
