import ImportedProofs.Discv5RequestEnd.RISCV64Rules
noncomputable section

namespace Discv5.RequestEnd.RISCV64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.RISCV64
open SendMessage (Layout)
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

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {c : Driver p base l i book d code initial}

def Event.steps : Event → Nat
  | .body xs => xs.length
  | .find xs ys => xs.length + ys.length
  | .remove xs ys => xs.length + ys.length
  | .search xs ys => xs.length + ys.length
  | .advance xs ys => xs.length + (ys.map LookupAdvance.RISCV64.Event.steps).sum

def Allowance (c : Driver p base l i book d code initial) : RequestEnd.Op → Nat → Prop
  | .body part, n => n = (localTrace base initial l i part).length
  | .find, n => n = (node_findEvents base).length + 133521
  | .remove _, n => n = (node_removeEvents base).length + Requirements.NodeRemove.RISCV64.bound
  | .search, n => n = (candidate_findEvents base).length + CandidateFind.RISCV64.bound
  | .advance k, n => ∃ u ks,
      List.Forall₂ (LookupAdvance.RISCV64.Allowance (c.advance k u)) (LookupAdvance.route (nextLookup i k)) ks ∧
      n = (lookup_advanceEvents base).length + ks.sum

def Budget (c : Driver p base l i book d code initial) (total : Nat) :=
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
    | find _ _ _ _ en run =>
      obtain ⟨_,_,_,size,_,last⟩ := RISCV64.discv5_node_find.equal.termination _ _ _ en
      have bound := (last _ _ run.1).trans size
      exact ⟨((node_findEvents base).length + 133521) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | remove _ _ _ _ _ en run =>
      have bound := (RISCV64.discv5_node_remove.equal.termination _ _ en).2 _ _ run.1
      exact ⟨((node_removeEvents base).length + Requirements.NodeRemove.RISCV64.bound) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | search _ _ _ _ _ en run =>
      have bound := (RISCV64.discv5_candidate_find.equal.termination _ _ _ en).2 _ _ run.1
      exact ⟨((candidate_findEvents base).length + CandidateFind.RISCV64.bound) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @advance _ u _ _ _ _ _ _ _ _ en run =>
      obtain ⟨ns,allow,bound⟩ := (en.env.bounded run).2
      exact ⟨((lookup_advanceEvents base).length + ns.sum) :: ks,
        .cons ⟨u,ns,allow,rfl⟩ tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩

theorem Entry.bounded (h : Entry c) {es} (run : Execution c es t) :
    es.length ≤ 9 ∧ Budget c (es.map Event.steps).sum :=
  ⟨run.length.trans_le (route_bound i),bounds (h.complete.2 _ _ run).1⟩
end Discv5.RequestEnd.RISCV64
