import ImportedProofs.Discv5LookupAdvance.RISCV64Rules
noncomputable section

namespace Discv5.LookupAdvance.RISCV64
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

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

variable {c : Driver p base l i peers d code initial}

def Event.steps : Event → Nat
  | .body xs => xs.length
  | .distances xs ys => xs.length + ys.length
  | .request xs ys => xs.length + (ys.map RequestStart.RISCV64.Event.steps).sum
  | .done xs ys => xs.length + ys.length

def Allowance (c : Driver p base l i peers d code initial) : LookupAdvance.Op → Nat → Prop
  | .body part, n => n = (localTrace base initial l i part).length
  | .distances _, n => n = (lookup_distancesEvents base).length + 393
  | .request pos trial prior, n => ∃ u ks,
      RequestStart.vacant l (ramView p u) = trial.allocated.map Fin.val ∧
      List.Forall₂ (RequestStart.RISCV64.Allowance (base := (childPC base .request_start)) (c.request pos trial prior u)) (RequestStart.script l (ramView p u)) ks ∧
      n = (request_startEvents base).length + ks.sum
  | .done, n => n = (emit_doneEvents base (lookupArea l i.lookup).base).length + 600

def Budget (c : Driver p base l i peers d code initial) (total : Nat) :=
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
    | @distances _ u _ _ _ _ _ _ _ _ _ en run =>
      obtain ⟨t,ys,w,bound,unique⟩ := RISCV64.discv5_lookup_distances.equal.termination p u (childPC base .lookup_distances) en
      have eq := (unique _ _ run).2
      rw [← eq] at bound
      exact ⟨((lookup_distancesEvents base).length + 393) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @request _ u _ pos trial prior _ _ first _ en run =>
      obtain ⟨ns,allow,bound⟩ := (en.env.bounded run).2
      exact ⟨((request_startEvents base).length + ns.sum) :: ks,
        .cons ⟨u,ns,first,allow,rfl⟩ tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @done _ u _ _ _ _ en run _ =>
      obtain ⟨_,_,_,bound,unique⟩ := RISCV64.discv5_emit_done.equal.termination p i.capacity u (childPC base .emit_done) en
      have eq := (unique _ _ run).2
      rw [← eq] at bound
      exact ⟨((emit_doneEvents base (lookupArea l i.lookup).base).length + 600) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩

theorem Entry.bounded (h : Entry c) {es} (run : Execution c es t) :
    es.length ≤ 119 ∧ Budget c (es.map Event.steps).sum :=
  ⟨run.length.trans_le (route_bound i h.origin.validInput),bounds (h.complete.2 _ _ run).1⟩

end Discv5.LookupAdvance.RISCV64
