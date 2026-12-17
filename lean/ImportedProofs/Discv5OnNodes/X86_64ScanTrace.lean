import ImportedProofs.Discv5OnNodes.X86_64Transfer
import ImportedProofs.Discv5LookupAdvance.X86_64Match
namespace Discv5.LookupAdvance.X86_64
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

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

variable {auth : MsgFinish.X86_64.Authority}
variable {c : Driver l i peers d code initial}

variable {r : Input} {peers' : Peers} {d' : SendMessage.Input} {other s' t' u u' : Cpu}
variable {c' : Driver l r peers' d' code other}

theorem scan_trace (same : ScanPublic c c')
    (g : Entry auth c) (g' : Entry auth c')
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
    cases part <;> simp only [localTrace,opener,closer,tallyEvents,resetEvents,inspectEvents,finishEvents,same.keys.slot,same.start]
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
        have pub : LookupDistances.X86_64.SamePublic u u' := by
          refine ⟨(h.pc.trans ((congrArg (fun z => childPC z .lookup_distances) same.start).trans h'.pc.symm)),(h.sp.trans h'.sp.symm),(h.back.trans ((congrArg (fun z => sitePC z 43) same.start).trans h'.back.symm)),
              arg.bases.1.trans bases.1.symm,arg.bases.2.trans bases.2.symm,?_⟩
          intro k hk
          rw [arg.bases.1,arg.bases.2,bases.1,bases.2]
          exact ⟨(identity_word lhs k hk).trans (identity_word lhs' k hk).symm,
            (identity_word rhs k hk).trans (identity_word rhs' k hk).symm⟩
        have eq := X86_64.discv5_lookup_distances.equal.publicTrace _ _ u u' _ _ _ _ en en' pub run run'
        rw [eq,same.start]
  case request.request pos trial prior pos' trial' prior' =>
    obtain ⟨rfl,kind,count,dist,pick⟩ := align
    cases first with
    | @request _ u _ _ _ _ _ h vacant current en run =>
      cases second with
      | @request _ u' _ _ _ _ _ h' vacant' current' en' run' =>
        have eq := scan_request same mem mem' kind count dist pick h vacant current h' vacant' current'
          en en' run run'
        rw [eq.1,same.start]
  case done.done =>
    cases first with
    | @done _ u _ _ h facts en run _ =>
      cases second with
      | @done _ u' _ _ h' facts' en' run' _ =>
        have tgt := facts'.target
        rw [← same.keys.slot] at tgt
        have pub : EmitDone.X86_64.SamePublic u u' :=
          ⟨(h.pc.trans ((congrArg (fun z => childPC z .emit_done) same.start).trans h'.pc.symm)),(h.sp.trans h'.sp.symm),(h.back.trans ((congrArg (fun z => sitePC z 67) same.start).trans h'.back.symm)),
              facts.target.trans tgt.symm,facts.field.trans facts'.field.symm,
              facts.buffer.trans facts'.buffer.symm,facts.capacity.trans (same.capacity.trans facts'.capacity.symm),
              facts.count.trans (same.used.trans facts'.count.symm)⟩
        rw [← same.capacity] at en'
        have eq := X86_64.discv5_emit_done.equal.publicTrace _ _ u u' _ _ _ _ en en' pub run run'
        rw [eq,same.start,same.keys.slot]

end Discv5.LookupAdvance.X86_64
