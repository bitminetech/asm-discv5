import ImportedProofs.Discv5RequestEnd.X86_64Rules
namespace Discv5.RequestEnd.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {c : Driver l i book d code initial}

def Event.steps : Event → Nat
  | .body xs => xs.length
  | .find xs ys => xs.length + ys.length
  | .remove xs ys => xs.length + ys.length
  | .search xs ys => xs.length + ys.length
  | .advance xs ys => xs.length + (ys.map LookupAdvance.X86_64.Event.steps).sum

def Allowance (c : Driver l i book d code initial) : RequestEnd.Op → Nat → Prop
  | .body part, n => n = (localTrace initial l i part).length
  | .find, n => n = (node_findEvents initial.rip (top l)).length + 135273
  | .remove _, n => n = (node_removeEvents initial.rip (top l)).length + Requirements.NodeRemove.X86_64.bound
  | .search, n => n = (candidate_findEvents initial.rip (top l)).length + CandidateFind.X86_64.bound
  | .advance k, n => ∃ u ks,
      List.Forall₂ (LookupAdvance.X86_64.Allowance (c.advance k u)) (LookupAdvance.route (nextLookup i k)) ks ∧
      n = (lookup_advanceEvents initial.rip (top l)).length + ks.sum

def Budget (c : Driver l i book d code initial) (total : Nat) :=
  ∃ ks, List.Forall₂ (Allowance c) (route i) ks ∧ total ≤ ks.sum

theorem bounds {xs es} (run : Chain (Audit auth c) xs s es t) :
    ∃ ks, List.Forall₂ (Allowance c) xs ks ∧ (es.map Event.steps).sum ≤ ks.sum := by
  induction run with
  | nil => exact ⟨[],.nil,le_rfl⟩
  | cons one _ ih =>
    obtain ⟨ks,tail,le⟩ := ih
    cases one with
    | @body _ _ part _ =>
      exact ⟨(localTrace initial l i part).length :: ks,.cons rfl tail,Nat.add_le_add (le_refl _) le⟩
    | find _ _ _ _ en run =>
      obtain ⟨_,_,_,size,_,last⟩ := X86_64.discv5_node_find.equal.termination _ _ en
      have bound := (last _ _ run.1).trans size
      exact ⟨((node_findEvents initial.rip (top l)).length + 135273) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | remove _ _ _ _ _ en run =>
      have bound := (X86_64.discv5_node_remove.equal.termination _ _ en).2 _ _ (Requirements.NodeRemove.X86_64.replay_native en run.1)
      exact ⟨((node_removeEvents initial.rip (top l)).length + Requirements.NodeRemove.X86_64.bound) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | search _ _ _ _ _ en run =>
      have bound := (X86_64.discv5_candidate_find.equal.termination _ _ en).2 _ _ run.1
      exact ⟨((candidate_findEvents initial.rip (top l)).length + CandidateFind.X86_64.bound) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @advance _ u _ _ _ _ _ _ _ _ en run =>
      obtain ⟨ns,allow,bound⟩ := (en.env.bounded run).2
      exact ⟨((lookup_advanceEvents initial.rip (top l)).length + ns.sum) :: ks,
        .cons ⟨u,ns,allow,rfl⟩ tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩

theorem Entry.bounded (h : Entry auth c) {es} (run : Execution c es t) :
    es.length ≤ 9 ∧ Budget c (es.map Event.steps).sum :=
  ⟨run.length.trans_le (route_bound i),bounds (h.complete.2 _ _ run).1⟩
end Discv5.RequestEnd.X86_64
