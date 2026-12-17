import ImportedProofs.Discv5LookupStart.RISCV64Rules
noncomputable section

namespace Discv5.LookupStart.RISCV64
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

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {c : Driver p base l i book d code initial}

def Event.steps : Event → Nat
  | .body xs => xs.length
  | .done xs ys => xs.length + ys.length
  | .clear xs ys => xs.length + ys.length
  | .copy xs ys => xs.length + ys.length
  | .insert xs ys => xs.length + ys.length
  | .advance xs ys => xs.length + (ys.map LookupAdvance.RISCV64.Event.steps).sum

def Allowance (c : Driver p base l i book d code initial) : LookupStart.Op → Nat → Prop
  | .body part, n => n = (localTrace base initial l part).length
  | .done, n => n = (emit_doneEvents base).length + 600
  | .clear _, n => n = (zeroEvents base).length + 9242
  | .copy _, n => n = (copyEvents base).length + 226
  | .insert _ _, n => n = (candidate_insertEvents base).length + 26000
  | .advance k, n => ∃ u ks,
      List.Forall₂ (LookupAdvance.RISCV64.Allowance (c.advance k u)) (LookupAdvance.route (lookup i k)) ks ∧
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
      exact ⟨(localTrace base initial l part).length :: ks,.cons rfl tail,Nat.add_le_add (le_refl _) le⟩
    | @done _ u _ _ _ _ _ en run =>
      obtain ⟨_,_,_,bound,unique⟩ := RISCV64.discv5_emit_done.equal.termination _ _ _ _ en
      rw [← (unique _ _ run).2] at bound
      exact ⟨((emit_doneEvents base).length + 600) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @clear _ u _ _ _ _ arg en run =>
      obtain ⟨_,_,_,len,unique⟩ := RISCV64.discv5_zero.equal.termination _ _ _ _ en
      rw [← (unique _ _ run).2,arg.dest.2] at len
      have bound := len.le
      exact ⟨((zeroEvents base).length + 9242) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @copy _ u _ _ _ _ arg en run =>
      have len := (RISCV64.discv5_copy.equal.termination _ _ _ en).2.1 _ _ run
      rw [Copy.RISCV64.output,Copy.RISCV64.count,arg.third] at len
      have bound := len.le
      exact ⟨((copyEvents base).length + 226) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @insert _ u _ _ _ _ _ _ _ _ _ _ en run =>
      obtain ⟨_,_,_,bound,_,_,_,unique⟩ := RISCV64.discv5_candidate_insert.equal.termination _ _ _ en
      rw [← (unique _ _ run).2] at bound
      exact ⟨((candidate_insertEvents base).length + 26000) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @advance _ u _ _ _ _ _ _ _ en run =>
      obtain ⟨ns,allow,bound⟩ := (en.env.bounded run).2
      exact ⟨((lookup_advanceEvents base).length + ns.sum) :: ks,
        .cons ⟨u,ns,allow,rfl⟩ tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩

theorem Entry.bounded (h : Entry c) {es} (run : Execution c es t) :
    es.length ≤ 1339 ∧ Budget c (es.map Event.steps).sum :=
  ⟨run.length.trans_le (route_bound i),bounds (h.complete.2 _ _ run).1⟩
end Discv5.LookupStart.RISCV64
