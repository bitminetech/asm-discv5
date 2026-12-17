import ImportedProofs.Discv5LookupAdvance.ARM64Rules
namespace Discv5.LookupAdvance.ARM64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.ARM64
open SendMessage (Layout)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

variable {c : Driver l i peers d code initial}

def Event.steps : Event → Nat
  | .body xs => xs.length
  | .distances xs ys => xs.length + ys.length
  | .request xs ys => xs.length + (ys.map RequestStart.ARM64.Event.steps).sum
  | .done xs ys => xs.length + ys.length

def Allowance (c : Driver l i peers d code initial) : LookupAdvance.Op → Nat → Prop
  | .body part, n => n = (localTrace initial l i part).length
  | .distances _, n => n = (lookup_distancesEvents initial.pc).length + 96
  | .request pos trial prior, n => ∃ u ks,
      RequestStart.vacant l u.mem = trial.allocated.map Fin.val ∧
      List.Forall₂ (RequestStart.ARM64.Allowance (c.request pos trial prior u)) (RequestStart.script l u.mem) ks ∧
      n = (request_startEvents initial.pc).length + ks.sum
  | .done, n => n = (emit_doneEvents initial.pc (lookupArea l i.lookup).base).length + 317

def Budget (c : Driver l i peers d code initial) (total : Nat) :=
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
    | @distances _ u _ _ _ _ _ _ _ _ _ en run =>
      obtain ⟨t,ys,w,bound,_⟩ := ARM64.discv5_lookup_distances.equal.termination u en
      have eq := ARM64.discv5_lookup_distances.equal.publicTrace u u _ _ _ _ en en
        ⟨rfl,rfl,rfl,rfl,rfl,fun _ _ => ⟨rfl,rfl⟩⟩ run w
      rw [← eq] at bound
      exact ⟨((lookup_distancesEvents initial.pc).length + 96) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @request _ u _ pos trial prior _ _ first _ en run =>
      obtain ⟨ns,allow,bound⟩ := (en.env.bounded run).2
      exact ⟨((request_startEvents initial.pc).length + ns.sum) :: ks,
        .cons ⟨u,ns,first,allow,rfl⟩ tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @done _ u _ _ _ _ en run _ =>
      obtain ⟨_,_,_,bound,unique⟩ := ARM64.discv5_emit_done.equal.termination i.capacity u en
      have eq := (unique _ _ run).2
      rw [← eq] at bound
      exact ⟨((emit_doneEvents initial.pc (lookupArea l i.lookup).base).length + 317) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩

theorem Entry.bounded (h : Entry c) {es} (run : Execution c es t) :
    es.length ≤ 119 ∧ Budget c (es.map Event.steps).sum :=
  ⟨run.length.trans_le (route_bound i h.origin.validInput),bounds (h.complete.2 _ _ run).1⟩

end Discv5.LookupAdvance.ARM64
