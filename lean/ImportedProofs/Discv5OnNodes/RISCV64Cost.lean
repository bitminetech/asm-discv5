import ImportedProofs.Discv5OnNodes.RISCV64Rules

noncomputable section
namespace Discv5.OnNodes.RISCV64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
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

open OnAddNode.RISCV64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : ENRDecode.RISCV64.LinkedImage} {x : Item}

variable {c : Driver p base l i d code initial}

def Event.steps : Event → Nat
  | .body xs => xs.length
  | .totalField xs ys => xs.length + ys.length
  | .totalItem xs ys => xs.length + ys.length
  | .loadId xs ys => xs.length + ys.length
  | .identify xs ys => xs.length + ys.length
  | .recordsField xs ys => xs.length + ys.length
  | .visit xs _ ys count => xs.length + (count + ys.nested)
  | .retire xs ys => xs.length + (ys.map RequestEnd.RISCV64.Event.steps).sum

def Allowance (c : Driver p base l i d code initial) : OnNodes.Op → Nat → Prop
  | .body part, n => n = (localTrace base initial l i part).length
  | .totalField, n => n = (msg_fieldEvents base).length + Discv5.Requirements.MsgField.RISCV64.bound
  | .totalItem, n => n = (item_uintEvents base).length + 68
  | .loadId, n => n = (load_beEvents base).length + 60
  | .identify, n => n = (request_matchEvents base).length + 19335
  | .recordsField, n => n = (msg_field_2Events base).length + Discv5.Requirements.MsgField.RISCV64.bound
  | .visit _ _, n => n = (nodes_recordEvents base).length + NodesRecord.RISCV64.stepLimit (ENRDecode.RISCV64.decoderBound c.image)
  | .retire, n => ∃ s u ns,
      List.Forall₂ (RequestEnd.RISCV64.Allowance (c.retire s u)) (RequestEnd.route (closing l i d (reader p s) (ramView p s))) ns ∧
      n = (request_endEvents base).length + ns.sum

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
    | @totalField _ u _ ys _ arg en run =>
      have bound := (links.field.termination _ _ _ en).2 _ _ run.1
      exact ⟨((msg_fieldEvents base).length + Discv5.Requirements.MsgField.RISCV64.bound) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @totalItem _ u _ ys _ arg _ en run =>
      obtain ⟨_,_,_,bound,unique⟩ := links.item.termination _ _ _ en
      rw [← (unique _ _ run).2] at bound
      exact ⟨((item_uintEvents base).length + 68) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @loadId _ u _ ys _ arg en run =>
      obtain ⟨_,_,_,_,bound,unique⟩ := links.load.termination _ _ _ _ en
      rw [← (unique _ _ run).2] at bound
      exact ⟨((load_beEvents base).length + 60) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @identify _ u _ ys _ arg _ en run =>
      obtain ⟨_,_,_,bound,unique,_⟩ := links.lookup.termination _ _ _ en
      rw [← (unique _ _ run).2] at bound
      exact ⟨((request_matchEvents base).length + 19335) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @recordsField _ u _ ys _ arg en run =>
      have bound := (links.field.termination _ _ _ en).2 _ _ run.1
      exact ⟨((msg_field_2Events base).length + Discv5.Requirements.MsgField.RISCV64.bound) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @visit _ u _ j x ys _ arg en env run _ =>
      have bound := (links.recordCall.termination _ _ _ u c.image en env).2 _ _ run
      exact ⟨((nodes_recordEvents base).length + NodesRecord.RISCV64.stepLimit (ENRDecode.RISCV64.decoderBound c.image)) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @retire s u _ ys _ arg en run _ =>
      obtain ⟨ns,allow,bound⟩ := ((links.finish.termination _ _ _ _ _ _ _ _ _ en).2 _ _ run).2
      exact ⟨((request_endEvents base).length + ns.sum) :: ks,
        .cons ⟨_,u,ns,allow,rfl⟩ tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩

theorem Entry.bounded (h : Entry c) {es} (run : Execution c es t) :
    es.length ≤ 5143 ∧ Budget c (es.map Event.steps).sum :=
  ⟨run.length.trans_le (route_limit i h.origin.before.decoded.valid),bounds (h.complete.2 _ _ run).1⟩

end Discv5.OnNodes.RISCV64
