import ImportedProofs.Discv5LookupAdvance.RISCV64Match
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

variable {peers' : Peers} {d' : SendMessage.Input} {other s' t' u u' : Machine}
variable {c' : Driver p base l i peers' d' code other}

theorem every_trace (same : Comparable c c')
    (g : Entry c) (g' : Entry c')
    {es fs} (left : Execution c es t) (right : Execution c' fs t') : es = fs := by
  have one := (g.complete.2 _ _ left).1
  have two := (g'.complete.2 _ _ right).1
  obtain ⟨opener,closer⟩ := local_trace same
  apply one.agree two
  intro op mem s e v s' e' v' first second
  cases op with
  | body part =>
    cases first
    cases second
    cases part <;> simp only [localTrace,opener,closer]
  | distances pos =>
    cases first with
    | @distances _ u _ _ _ cand h arg here lhs rhs en run =>
      cases second with
      | @distances _ u' _ _ _ cand' h' arg' here' lhs' rhs' en' run' =>
        have id := Option.some.inj (here.symm.trans here')
        subst cand'
        have pub : LookupDistances.RISCV64.SamePublic p p u u' := by
          refine ⟨⟨arg.bases.1.trans arg'.bases.1.symm,arg.bases.2.trans arg'.bases.2.symm,((h.bounds g.origin).1.trans (h'.bounds g'.origin).1.symm),(h.back.trans h'.back.symm)⟩,?_⟩
          intro k hk
          rw [arg.bases.1,arg.bases.2,arg'.bases.1,arg'.bases.2]
          exact ⟨(lhs k hk).trans (lhs' k hk).symm,(rhs k hk).trans (rhs' k hk).symm⟩
        have eq := RISCV64.discv5_lookup_distances.equal.publicTrace p p u u' _ _ _ _ _ en en' pub run run'
        rw [eq]
  | request pos trial prior =>
    cases first with
    | @request _ u _ _ _ _ _ h vacant current en run =>
      cases second with
      | @request _ u' _ _ _ _ _ h' vacant' current' en' run' =>
        have pub := request_public same mem h vacant current h' vacant' current'
        have eq := RISCV64.discv5_request_start.equal.publicTrace
          p (childPC base .request_start) l _ _ _ (loan l code) u u' (c.request pos trial prior u) (c'.request pos trial prior u') en en' pub _ _ _ _ run run'
        rw [eq]
  | done =>
    cases first with
    | @done _ u _ _ h facts en run _ =>
      cases second with
      | @done _ u' _ _ h' facts' en' run' _ =>
        have pub : EmitDone.RISCV64.SamePublic p p u u' :=
          ⟨(by rw [stackPointer,stackPointer,h.sp,h'.sp]),(h.back.trans h'.back.symm),facts.scratch.trans facts'.scratch.symm,
              facts.target.trans facts'.target.symm,
              facts.buffer.trans facts'.buffer.symm,facts.capacity.trans facts'.capacity.symm,
              facts.count.trans facts'.count.symm⟩
        have eq := RISCV64.discv5_emit_done.equal.publicTrace p p _ _ u u' _ _ _ _ _ en en' pub run run'
        rw [eq]

end Discv5.LookupAdvance.RISCV64
