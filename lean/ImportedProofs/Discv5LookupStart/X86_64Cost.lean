import ImportedProofs.Discv5LookupStart.X86_64Rules
namespace Discv5.LookupStart.X86_64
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

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {c : Driver l i book d code initial}

def Event.steps : Event → Nat
  | .body xs => xs.length
  | .done xs ys => xs.length + ys.length
  | .clear xs ys => xs.length + ys.length
  | .copy xs ys => xs.length + ys.length
  | .insert xs ys => xs.length + ys.length
  | .advance xs ys => xs.length + (ys.map LookupAdvance.X86_64.Event.steps).sum

def Allowance (c : Driver l i book d code initial) : LookupStart.Op → Nat → Prop
  | .body part, n => n = (localTrace initial l part).length
  | .done, n => n = (emit_doneEvents initial.rip (top l)).length + 160
  | .clear _, n => n = (zeroEvents initial.rip (top l)).length + 1853
  | .copy _, n => n = (copyEvents initial.rip (top l)).length + 36
  | .insert _ _, n => n = (candidate_insertEvents initial.rip (top l)).length + 10000
  | .advance k, n => ∃ u ks,
      List.Forall₂ (LookupAdvance.X86_64.Allowance (c.advance k u)) (LookupAdvance.route (lookup i k)) ks ∧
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
      exact ⟨(localTrace initial l part).length :: ks,.cons rfl tail,Nat.add_le_add (le_refl _) le⟩
    | @done _ u _ _ _ _ _ en run =>
      obtain ⟨_,_,_,bound,unique⟩ := X86_64.discv5_emit_done.equal.termination _ _ _ en
      rw [← (unique _ _ run).2] at bound
      exact ⟨((emit_doneEvents initial.rip (top l)).length + 160) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @clear _ u _ _ _ _ arg en run =>
      have bound := ((X86_64.discv5_zero.equal.termination _ _ en).2 _ _ run.1).2
      rw [arg.dest.2] at bound
      exact ⟨((zeroEvents initial.rip (top l)).length + 1853) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @copy _ u _ _ _ _ arg en run =>
      have len := ((X86_64.discv5_copy.equal.termination _ _ en).2.1 _ _ run).2
      rw [arg.third] at len
      have bound := len.le
      exact ⟨((copyEvents initial.rip (top l)).length + 36) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @insert _ u _ _ _ _ _ _ _ _ _ _ en run =>
      obtain ⟨_,_,_,bound,_,_,_,unique⟩ := (X86_64.discv5_candidate_insert.equal.termination _ _ en).1
      rw [← (unique _ _ run).2] at bound
      exact ⟨((candidate_insertEvents initial.rip (top l)).length + 10000) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @advance _ u _ _ _ _ _ _ _ en run =>
      obtain ⟨ns,allow,bound⟩ := (en.env.bounded run).2
      exact ⟨((lookup_advanceEvents initial.rip (top l)).length + ns.sum) :: ks,
        .cons ⟨u,ns,allow,rfl⟩ tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩

theorem Entry.bounded (h : Entry auth c) {es} (run : Execution c es t) :
    es.length ≤ 1339 ∧ Budget c (es.map Event.steps).sum :=
  ⟨run.length.trans_le (route_bound i),bounds (h.complete.2 _ _ run).1⟩
end Discv5.LookupStart.X86_64
