import ImportedProofs.Discv5OnPong.RISCV64Rules
noncomputable section

namespace Discv5.OnPong.RISCV64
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

variable {c : Driver p base l i d code initial}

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
  | .retire xs ys => xs.length + (ys.map RequestEnd.RISCV64.Event.steps).sum
  | .find xs ys => xs.length + ys.length
  | .request xs ys => xs.length + (ys.map RequestStart.RISCV64.Event.steps).sum

def Allowance (c : Driver p base l i d code initial) : OnPong.Op → Nat → Prop
  | .body part, n => n = (localTrace base initial l i d part).length
  | .seqField, n => n = (msg_fieldEvents base).length + Discv5.Requirements.MsgField.RISCV64.bound
  | .seqItem, n => n = (item_uintEvents base).length + 68
  | .loadId, n => n = (load_beEvents base).length + 60
  | .identify, n => n = (request_matchEvents base).length + 19335
  | .ipField, n => n = (msg_field_4Events base).length + Discv5.Requirements.MsgField.RISCV64.bound
  | .portField, n => n = (msg_field_5Events base).length + Discv5.Requirements.MsgField.RISCV64.bound
  | .portItem, n => n = (item_uint_6Events base).length + 68
  | .reserve, n => n = (actionEvents base).length + 451
  | .copyIP, n => n = (copyEvents base).length + (7 * (seen i).bytes.length + 2)
  | .copyId, n => n = (copy_9Events base).length + (7 * 32 + 2)
  | .retire, n => ∃ u ns,
      List.Forall₂ (RequestEnd.RISCV64.Allowance (c.retire u)) (RequestEnd.route (ending l i (after i d) (indexOf i))) ns ∧
      n = (request_endEvents base).length + ns.sum
  | .find, n => n = (node_findEvents base).length + 133521
  | .request, n => ∃ u ns,
      List.Forall₂ (RequestStart.RISCV64.Allowance (c.request u)) (RequestStart.script (sendLayout l) (ramView p u)) ns ∧
      n = (request_startEvents base).length + ns.sum

def Budget (c : Driver p base l i d code initial) (total : Nat) :=
  ∃ ks, List.Forall₂ (Allowance c) (route i d) ks ∧ total ≤ ks.sum

theorem bounds {xs es} (run : Chain (Audit c) xs s es t) :
    ∃ ks, List.Forall₂ (Allowance c) xs ks ∧ (es.map Event.steps).sum ≤ ks.sum := by
  induction run with
  | nil => exact ⟨[],.nil,le_rfl⟩
  | cons one _ ih =>
    obtain ⟨ks,tail,le⟩ := ih
    cases one with
    | @body _ _ part _ =>
      exact ⟨(localTrace base initial l i d part).length :: ks,.cons rfl tail,Nat.add_le_add (le_refl _) le⟩
    | @seqField _ u _ ys _ arg en run =>
      have bound := (links.field.termination _ _ _ en).2 _ _ run.1
      exact ⟨((msg_fieldEvents base).length + Discv5.Requirements.MsgField.RISCV64.bound) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @seqItem _ u _ ys _ arg _ en run =>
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
    | @ipField _ u _ ys _ arg en run =>
      have bound := (links.field.termination _ _ _ en).2 _ _ run.1
      exact ⟨((msg_field_4Events base).length + Discv5.Requirements.MsgField.RISCV64.bound) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @portField _ u _ ys _ arg en run =>
      have bound := (links.field.termination _ _ _ en).2 _ _ run.1
      exact ⟨((msg_field_5Events base).length + Discv5.Requirements.MsgField.RISCV64.bound) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @portItem _ u _ ys _ arg _ en run =>
      obtain ⟨_,_,_,bound,unique⟩ := links.item.termination _ _ _ en
      rw [← (unique _ _ run).2] at bound
      exact ⟨((item_uint_6Events base).length + 68) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @reserve _ u _ ys _ arg _ en run =>
      obtain ⟨_,_,_,bound,unique⟩ := links.action.termination _ _ _ _ en
      rw [← (unique _ _ run).2,arg.bytes] at bound
      exact ⟨((actionEvents base).length + 451) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @copyIP _ u _ ys _ arg _ en run =>
      have bound := ((links.copy.termination _ _ _ en).2.1 _ _ run).le
      change ys.length ≤ 7 * (Copy.RISCV64.count u).toNat + 2 at bound
      rw [arg.length] at bound
      exact ⟨((copyEvents base).length + (7 * (seen i).bytes.length + 2)) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @copyId _ u _ ys _ arg en run =>
      have bound := ((links.copy.termination _ _ _ en).2.1 _ _ run).le
      change ys.length ≤ 7 * (Copy.RISCV64.count u).toNat + 2 at bound
      rw [arg.length] at bound
      exact ⟨((copy_9Events base).length + (7 * 32 + 2)) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @retire _ u _ ys _ arg en run =>
      obtain ⟨ns,allow,bound⟩ := ((links.finish.termination _ _ _ _ _ _ _ _ _ en).2 _ _ run).2
      exact ⟨((request_endEvents base).length + ns.sum) :: ks,
        .cons ⟨u,ns,allow,rfl⟩ tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @find _ u _ ys _ arg _ en run =>
      obtain ⟨_,_,_,bound,unique,_⟩ := links.find.termination _ _ _ en
      rw [← (unique _ _ run).2] at bound
      exact ⟨((node_findEvents base).length + 133521) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @request _ u _ ys _ arg en run =>
      obtain ⟨ns,allow,bound⟩ := ((links.start.termination _ _ _ _ _ _ _ _ en).2 _ _ run).2
      exact ⟨((request_startEvents base).length + ns.sum) :: ks,
        .cons ⟨u,ns,allow,rfl⟩ tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩

theorem Entry.bounded (h : Entry c) {es} (run : Execution c es t) :
    es.length ≤ 32 ∧ Budget c (es.map Event.steps).sum :=
  ⟨run.length.trans_le (route_bound i d),bounds (h.complete.2 _ _ run).1⟩

end Discv5.OnPong.RISCV64
