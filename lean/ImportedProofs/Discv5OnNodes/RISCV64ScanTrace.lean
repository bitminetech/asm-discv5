import ImportedProofs.Discv5OnNodes.RISCV64Transfer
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

variable {r : Input} {peers' : Peers} {d' : SendMessage.Input} {other s' t' u u' : Machine}
variable {c' : Driver p base l r peers' d' code other}

theorem scan_trace (same : ScanPublic c c')
    (g : Entry c) (g' : Entry c')
    {es fs} (left : Execution c es t) (right : Execution c' fs t') : es = fs := by
  have one := (g.complete.2 _ _ left).1
  have two := (g'.complete.2 _ _ right).1
  obtain ⟨opener,closer⟩ := scan_local same
  apply agree_choice one two same.keys.order
  intro op mem next mem' align s e v s' e' v' first second
  cases op <;> cases next <;> simp only [Op.choice,Choice.body.injEq,Choice.distances.injEq,Choice.request.injEq] at align <;> try contradiction
  case body.body part part' =>
    subst part'
    cases first
    cases second
    cases part <;> simp only [localTrace,opener,closer,tallyEvents,resetEvents,inspectEvents,finishEvents,same.keys.slot]
  case distances.distances pos pos' =>
    subst pos'
    cases first with
    | @distances _ u _ _ _ cand h arg here lhs rhs en run =>
      cases second with
      | @distances _ u' _ _ _ cand' h' arg' here' lhs' rhs' en' run' =>
        have id := (same.keys.at_index here here').1
        have bases := arg'.bases
        rw [← same.keys.slot] at bases
        rw [← same.keys.slot,← same.keys.target] at lhs'
        rw [← same.keys.slot,← id] at rhs'
        have pub : LookupDistances.RISCV64.SamePublic p p u u' := by
          refine ⟨⟨arg.bases.1.trans bases.1.symm,arg.bases.2.trans bases.2.symm,((h.bounds g.origin).1.trans (h'.bounds g'.origin).1.symm),(h.back.trans h'.back.symm)⟩,?_⟩
          intro k hk
          rw [arg.bases.1,arg.bases.2,bases.1,bases.2]
          exact ⟨(lhs k hk).trans (lhs' k hk).symm,(rhs k hk).trans (rhs' k hk).symm⟩
        have eq := RISCV64.discv5_lookup_distances.equal.publicTrace p p u u' _ _ _ _ _ en en' pub run run'
        rw [eq]
  case request.request pos trial prior pos' trial' prior' =>
    obtain ⟨rfl,kind,count,dist,pick⟩ := align
    cases first with
    | @request _ u _ _ _ _ _ h vacant current en run =>
      cases second with
      | @request _ u' _ _ _ _ _ h' vacant' current' en' run' =>
        have eq := scan_request same mem mem' kind count dist pick h vacant current h' vacant' current'
          en en' run run'
        rw [eq.1]
  case done.done =>
    cases first with
    | @done _ u _ _ h facts en run _ =>
      cases second with
      | @done _ u' _ _ h' facts' en' run' _ =>
        have tgt := facts'.target
        rw [← same.keys.slot] at tgt
        have pub : EmitDone.RISCV64.SamePublic p p u u' :=
          ⟨(by rw [stackPointer,stackPointer,h.sp,h'.sp]),(h.back.trans h'.back.symm),facts.scratch.trans facts'.scratch.symm,
              facts.target.trans tgt.symm,
              facts.buffer.trans facts'.buffer.symm,facts.capacity.trans (same.capacity.trans facts'.capacity.symm),
              facts.count.trans (same.used.trans facts'.count.symm)⟩
        rw [← same.capacity] at en'
        have eq := RISCV64.discv5_emit_done.equal.publicTrace p p _ _ u u' _ _ _ _ _ en en' pub run run'
        rw [eq,same.keys.slot]

end Discv5.LookupAdvance.RISCV64
