import ImportedProofs.Discv5OnPong.ARM64Rules
namespace Discv5.OnPong.ARM64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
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
  | .retire xs ys => xs.length + (ys.map RequestEnd.ARM64.Event.steps).sum
  | .find xs ys => xs.length + ys.length
  | .request xs ys => xs.length + (ys.map RequestStart.ARM64.Event.steps).sum

def Allowance (c : Driver l i d code initial) : OnPong.Op → Nat → Prop
  | .body part, n => n = (localTrace initial l i d part).length
  | .seqField, n => n = (msg_fieldEvents initial.pc).length + Discv5.Requirements.MsgField.ARM64.bound
  | .seqItem, n => n = (item_uintEvents initial.pc).length + 51
  | .loadId, n => n = (load_beEvents initial.pc).length + 44
  | .identify, n => n = (request_matchEvents initial.pc).length + 15386
  | .ipField, n => n = (msg_field_4Events initial.pc).length + Discv5.Requirements.MsgField.ARM64.bound
  | .portField, n => n = (msg_field_5Events initial.pc).length + Discv5.Requirements.MsgField.ARM64.bound
  | .portItem, n => n = (item_uint_6Events initial.pc).length + 51
  | .reserve, n => n = (actionEvents initial.pc).length + 359
  | .copyIP, n => n = (copyEvents initial.pc).length + (5 * (seen i).bytes.length + 4)
  | .copyId, n => n = (copy_9Events initial.pc).length + (5 * 32 + 4)
  | .retire, n => ∃ u ns,
      List.Forall₂ (RequestEnd.ARM64.Allowance (c.retire u)) (RequestEnd.route (ending l i (after i d) (indexOf i))) ns ∧
      n = (request_endEvents initial.pc).length + ns.sum
  | .find, n => n = (node_findEvents initial.pc).length + 105658
  | .request, n => ∃ u ns,
      List.Forall₂ (RequestStart.ARM64.Allowance (c.request u)) (RequestStart.script (sendLayout l) u.mem) ns ∧
      n = (request_startEvents initial.pc).length + ns.sum

def Budget (c : Driver l i d code initial) (total : Nat) :=
  ∃ ks, List.Forall₂ (Allowance c) (route i d) ks ∧ total ≤ ks.sum

theorem bounds {xs es} (run : Chain (Audit c) xs s es t) :
    ∃ ks, List.Forall₂ (Allowance c) xs ks ∧ (es.map Event.steps).sum ≤ ks.sum := by
  induction run with
  | nil => exact ⟨[],.nil,le_rfl⟩
  | cons one _ ih =>
    obtain ⟨ks,tail,le⟩ := ih
    cases one with
    | @body _ _ part _ =>
      exact ⟨(localTrace initial l i d part).length :: ks,.cons rfl tail,Nat.add_le_add (le_refl _) le⟩
    | @seqField _ u _ ys _ arg en run =>
      obtain ⟨_,_,done,_,bound⟩ := (links.field.termination _ _ en).1
      have eq := links.field.publicTrace _ _ _ _ _ _ _ _ en en
        ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ run done
      rw [← eq] at bound
      exact ⟨((msg_fieldEvents initial.pc).length + Discv5.Requirements.MsgField.ARM64.bound) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @seqItem _ u _ ys _ arg _ en run =>
      obtain ⟨_,_,done,bound,_⟩ := links.item.termination _ en
      have eq := links.item.publicTrace _ _ _ _ _ _ en en
        ⟨rfl,rfl,rfl,rfl,rfl,fun _ => rfl,fun _ _ => rfl,fun _ => ⟨rfl,rfl⟩⟩ run done
      rw [← eq] at bound
      exact ⟨((item_uintEvents initial.pc).length + 51) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @loadId _ u _ ys _ arg en run =>
      obtain ⟨_,_,done,_,bound,_⟩ := links.load.termination _ _ en
      have eq := links.load.publicTrace _ _ _ _ _ _ _ en en ⟨rfl,rfl,rfl,rfl⟩ run done
      rw [← eq] at bound
      exact ⟨((load_beEvents initial.pc).length + 44) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @identify _ u _ ys _ arg _ en run =>
      obtain ⟨_,_,_,_,_,_,last⟩ := links.lookup.termination _ en
      have bound := last _ _ run.1
      exact ⟨((request_matchEvents initial.pc).length + 15386) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @ipField _ u _ ys _ arg en run =>
      obtain ⟨_,_,done,_,bound⟩ := (links.field.termination _ _ en).1
      have eq := links.field.publicTrace _ _ _ _ _ _ _ _ en en
        ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ run done
      rw [← eq] at bound
      exact ⟨((msg_field_4Events initial.pc).length + Discv5.Requirements.MsgField.ARM64.bound) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @portField _ u _ ys _ arg en run =>
      obtain ⟨_,_,done,_,bound⟩ := (links.field.termination _ _ en).1
      have eq := links.field.publicTrace _ _ _ _ _ _ _ _ en en
        ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ run done
      rw [← eq] at bound
      exact ⟨((msg_field_5Events initial.pc).length + Discv5.Requirements.MsgField.ARM64.bound) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @portItem _ u _ ys _ arg _ en run =>
      obtain ⟨_,_,done,bound,_⟩ := links.item.termination _ en
      have eq := links.item.publicTrace _ _ _ _ _ _ en en
        ⟨rfl,rfl,rfl,rfl,rfl,fun _ => rfl,fun _ _ => rfl,fun _ => ⟨rfl,rfl⟩⟩ run done
      rw [← eq] at bound
      exact ⟨((item_uint_6Events initial.pc).length + 51) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @reserve _ u _ ys _ arg _ en run =>
      obtain ⟨_,_,_,bound,unique⟩ := links.action.termination _ _ en
      rw [← (unique _ _ run).2,arg.bytes] at bound
      exact ⟨((actionEvents initial.pc).length + 359) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @copyIP _ u _ ys _ arg _ en run =>
      obtain ⟨_,_,_,_,_,bound,unique,_⟩ := links.copy.termination _ en
      rw [← (unique _ _ run).2,arg.length] at bound
      exact ⟨((copyEvents initial.pc).length + (5 * (seen i).bytes.length + 4)) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @copyId _ u _ ys _ arg en run =>
      obtain ⟨_,_,_,_,_,bound,unique,_⟩ := links.copy.termination _ en
      rw [← (unique _ _ run).2,arg.length] at bound
      exact ⟨((copy_9Events initial.pc).length + (5 * 32 + 4)) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @retire _ u _ ys _ arg en run =>
      obtain ⟨ns,allow,bound⟩ := ((links.finish.termination _ _ _ _ _ _ _ en).2 _ _ run).2
      exact ⟨((request_endEvents initial.pc).length + ns.sum) :: ks,
        .cons ⟨u,ns,allow,rfl⟩ tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @find _ u _ ys _ arg _ en run =>
      obtain ⟨_,_,_,_,_,_,last⟩ := links.find.termination _ en
      have bound := last _ _ run.1
      exact ⟨((node_findEvents initial.pc).length + 105658) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @request _ u _ ys _ arg en run =>
      obtain ⟨ns,allow,bound⟩ := ((links.start.termination _ _ _ _ _ _ en).2 _ _ run).2
      exact ⟨((request_startEvents initial.pc).length + ns.sum) :: ks,
        .cons ⟨u,ns,allow,rfl⟩ tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩

theorem Entry.bounded (h : Entry c) {es} (run : Execution c es t) :
    es.length ≤ 32 ∧ Budget c (es.map Event.steps).sum :=
  ⟨run.length.trans_le (route_bound i d),bounds (h.complete.2 _ _ run).1⟩

end Discv5.OnPong.ARM64
