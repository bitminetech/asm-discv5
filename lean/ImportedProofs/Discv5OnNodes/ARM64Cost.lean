import ImportedProofs.Discv5OnNodes.ARM64Rules

noncomputable section
namespace Discv5.OnNodes.ARM64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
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

open OnAddNode.ARM64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : NodesRecord.ARM64.Binding} {x : Item}

variable {c : Driver l i d code initial}

def Event.steps : Event → Nat
  | .body xs => xs.length
  | .totalField xs ys => xs.length + ys.length
  | .totalItem xs ys => xs.length + ys.length
  | .loadId xs ys => xs.length + ys.length
  | .identify xs ys => xs.length + ys.length
  | .recordsField xs ys => xs.length + ys.length
  | .visit xs _ ys count => xs.length + (count + ys.nested)
  | .retire xs ys => xs.length + (ys.map RequestEnd.ARM64.Event.steps).sum

def Allowance (c : Driver l i d code initial) : OnNodes.Op → Nat → Prop
  | .body part, n => n = (localTrace initial l i part).length
  | .totalField, n => n = (msg_fieldEvents initial.pc).length + Discv5.Requirements.MsgField.ARM64.bound
  | .totalItem, n => n = (item_uintEvents initial.pc).length + 51
  | .loadId, n => n = (load_beEvents initial.pc).length + 44
  | .identify, n => n = (request_matchEvents initial.pc).length + 15386
  | .recordsField, n => n = (msg_field_2Events initial.pc).length + Discv5.Requirements.MsgField.ARM64.bound
  | .visit _ _, n => n = (nodes_recordEvents initial.pc).length + NodesRecord.ARM64.stepLimit (ENRDecode.ARM64.instructionCeiling)
  | .retire, n => ∃ s u ns,
      List.Forall₂ (RequestEnd.ARM64.Allowance (c.retire s u)) (RequestEnd.route (closing l i d (reader s) s.mem)) ns ∧
      n = (request_endEvents initial.pc).length + ns.sum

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
    | @totalField _ u _ ys _ arg en run =>
      obtain ⟨_,_,done,_,bound⟩ := (links.field.termination _ _ en).1
      have eq := links.field.publicTrace _ _ _ _ _ _ _ _ en en
        ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ run done
      rw [← eq] at bound
      exact ⟨((msg_fieldEvents initial.pc).length + Discv5.Requirements.MsgField.ARM64.bound) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @totalItem _ u _ ys _ arg _ en run =>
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
    | @recordsField _ u _ ys _ arg en run =>
      obtain ⟨_,_,done,_,bound⟩ := (links.field.termination _ _ en).1
      have eq := links.field.publicTrace _ _ _ _ _ _ _ _ en en
        ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ run done
      rw [← eq] at bound
      exact ⟨((msg_field_2Events initial.pc).length + Discv5.Requirements.MsgField.ARM64.bound) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @visit _ u _ j x ys _ arg en env run _ =>
      have bound := (links.recordCall.termination _ u c.image en env).2 _ _ run
      exact ⟨((nodes_recordEvents initial.pc).length + NodesRecord.ARM64.stepLimit (ENRDecode.ARM64.instructionCeiling)) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @retire s u _ ys _ arg en run _ =>
      obtain ⟨ns,allow,bound⟩ := ((links.finish.termination _ _ _ _ _ _ _ en).2 _ _ run).2
      exact ⟨((request_endEvents initial.pc).length + ns.sum) :: ks,
        .cons ⟨_,u,ns,allow,rfl⟩ tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩

theorem Entry.bounded (h : Entry c) {es} (run : Execution c es t) :
    es.length ≤ 5143 ∧ Budget c (es.map Event.steps).sum :=
  ⟨run.length.trans_le (route_limit i h.origin.before.decoded.valid),bounds (h.complete.2 _ _ run).1⟩

end Discv5.OnNodes.ARM64
