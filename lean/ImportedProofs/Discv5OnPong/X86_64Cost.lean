import ImportedProofs.Discv5OnPong.X86_64Rules
namespace Discv5.OnPong.X86_64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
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

variable {c : Driver l i d code initial}

def Event.steps : Event → Nat
  | .body xs => xs.length
  | .seqField xs ys => xs.length + ys.length
  | .seqItem xs ys => xs.length + ys.length
  | .loadId xs ys => xs.length + ys.length
  | .identify xs ys => xs.length + ys.length
  | .ipField xs ys => xs.length + ys.length
  | .portField xs ys => xs.length + ys.length
  | .portItem xs ys => xs.length + ys.length
  | .reserve xs ys => xs.length + ys.length
  | .copyIP xs ys => xs.length + ys.length
  | .copyId xs ys => xs.length + ys.length
  | .retire xs ys => xs.length + (ys.map RequestEnd.X86_64.Event.steps).sum
  | .find xs ys => xs.length + ys.length
  | .request xs ys => xs.length + (ys.map RequestStart.X86_64.Event.steps).sum

def Allowance (c : Driver l i d code initial) : OnPong.Op → Nat → Prop
  | .body part, n => n = (localTrace initial l i d part).length
  | .seqField, n => n = (msg_fieldEvents initial.rip (top l)).length + Discv5.Requirements.MsgField.X86_64.bound
  | .seqItem, n => n = (item_uintEvents initial.rip (top l)).length + 65
  | .loadId, n => n = (load_beEvents initial.rip (top l)).length + 68
  | .identify, n => n = (request_matchEvents initial.rip (top l)).length + 19607
  | .ipField, n => n = (msg_field_4Events initial.rip (top l)).length + Discv5.Requirements.MsgField.X86_64.bound
  | .portField, n => n = (msg_field_5Events initial.rip (top l)).length + Discv5.Requirements.MsgField.X86_64.bound
  | .portItem, n => n = (item_uint_6Events initial.rip (top l)).length + 65
  | .reserve, n => n = (takePortTrace initial.rip (top l) ++ actionEvents initial.rip (top l)).length + 120
  | .copyIP, n => n = (copyEvents initial.rip (top l)).length + ((seen i).bytes.length + 4)
  | .copyId, n => n = (copy_9Events initial.rip (top l)).length + (32 + 4)
  | .retire, n => ∃ u ns,
      List.Forall₂ (RequestEnd.X86_64.Allowance (c.retire u)) (RequestEnd.route (ending l i (after i d) (indexOf i))) ns ∧
      n = (request_endEvents initial.rip (top l)).length + ns.sum
  | .find, n => n = (node_findEvents initial.rip (top l)).length + 135273
  | .request, n => ∃ u ns,
      List.Forall₂ (RequestStart.X86_64.Allowance (c.request u)) (RequestStart.script (sendLayout l) (byteView u.mem)) ns ∧
      n = (request_startEvents initial.rip (top l)).length + ns.sum

def Budget (c : Driver l i d code initial) (total : Nat) :=
  ∃ ks, List.Forall₂ (Allowance c) (route i d) ks ∧ total ≤ ks.sum

theorem bounds {xs es} (run : Chain (Audit auth c) xs s es t) :
    ∃ ks, List.Forall₂ (Allowance c) xs ks ∧ (es.map Event.steps).sum ≤ ks.sum := by
  induction run with
  | nil => exact ⟨[],.nil,le_rfl⟩
  | cons one _ ih =>
    obtain ⟨ks,tail,le⟩ := ih
    cases one with
    | @body _ _ part _ =>
      exact ⟨(localTrace initial l i d part).length :: ks,.cons rfl tail,Nat.add_le_add (le_refl _) le⟩
    | @seqField _ u _ ys _ arg en run =>
      have bound := (links.field.termination _ _ _ en).2 _ _ run.1
      exact ⟨((msg_fieldEvents initial.rip (top l)).length + Discv5.Requirements.MsgField.X86_64.bound) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @seqItem _ u _ ys _ arg _ en run =>
      obtain ⟨_,_,_,bound,unique⟩ := links.item.termination _ _ en
      rw [← (unique _ _ run).2] at bound
      exact ⟨((item_uintEvents initial.rip (top l)).length + 65) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @loadId _ u _ ys _ arg en run =>
      obtain ⟨_,_,_,_,bound,unique⟩ := links.load.termination _ _ _ en
      rw [← (unique _ _ run).2] at bound
      exact ⟨((load_beEvents initial.rip (top l)).length + 68) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @identify _ u _ ys _ arg _ en run =>
      obtain ⟨_,_,_,bound,unique,_⟩ := links.lookup.termination _ _ en
      rw [← (unique _ _ run).2] at bound
      exact ⟨((request_matchEvents initial.rip (top l)).length + 19607) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @ipField _ u _ ys _ arg en run =>
      have bound := (links.field.termination _ _ _ en).2 _ _ run.1
      exact ⟨((msg_field_4Events initial.rip (top l)).length + Discv5.Requirements.MsgField.X86_64.bound) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @portField _ u _ ys _ arg en run =>
      have bound := (links.field.termination _ _ _ en).2 _ _ run.1
      exact ⟨((msg_field_5Events initial.rip (top l)).length + Discv5.Requirements.MsgField.X86_64.bound) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @portItem _ u _ ys _ arg _ en run =>
      obtain ⟨_,_,_,bound,unique⟩ := links.item.termination _ _ en
      rw [← (unique _ _ run).2] at bound
      exact ⟨((item_uint_6Events initial.rip (top l)).length + 65) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @reserve _ u _ ys _ _ arg _ en run =>
      obtain ⟨_,_,_,bound,unique⟩ := links.action.termination _ _ _ en
      rw [← (unique _ _ run).2,arg.bytes] at bound
      exact ⟨((takePortTrace initial.rip (top l) ++ actionEvents initial.rip (top l)).length + 120) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @copyIP _ u _ ys _ arg _ en run =>
      have bound := ((links.copy.termination _ _ en).2.1 _ _ run).2.le
      rw [arg.length] at bound
      exact ⟨((copyEvents initial.rip (top l)).length + ((seen i).bytes.length + 4)) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @copyId _ u _ ys _ arg en run =>
      have bound := ((links.copy.termination _ _ en).2.1 _ _ run).2.le
      rw [arg.length] at bound
      exact ⟨((copy_9Events initial.rip (top l)).length + (32 + 4)) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @retire _ u _ ys _ arg en run =>
      obtain ⟨ns,allow,bound⟩ := ((links.finish.termination _ _ _ _ _ _ _ _ en).2 _ _ run).2
      exact ⟨((request_endEvents initial.rip (top l)).length + ns.sum) :: ks,
        .cons ⟨u,ns,allow,rfl⟩ tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @find _ u _ ys _ arg _ en run =>
      obtain ⟨_,_,_,bound,unique,_⟩ := links.find.termination _ _ en
      rw [← (unique _ _ run).2] at bound
      exact ⟨((node_findEvents initial.rip (top l)).length + 135273) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @request _ u _ ys _ arg en run =>
      obtain ⟨ns,allow,bound⟩ := ((links.start.termination _ _ _ _ _ _ _ en).2 _ _ run).2
      exact ⟨((request_startEvents initial.rip (top l)).length + ns.sum) :: ks,
        .cons ⟨u,ns,allow,rfl⟩ tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩

theorem Entry.bounded (h : Entry auth c) {es} (run : Execution c es t) :
    es.length ≤ 32 ∧ Budget c (es.map Event.steps).sum :=
  ⟨run.length.trans_le (route_bound i d),bounds (h.complete.2 _ _ run).1⟩

end Discv5.OnPong.X86_64
