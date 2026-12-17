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

variable {peers' : Peers} {d' : SendMessage.Input} {other s' t' u u' : Cpu}
variable {c' : Driver l i peers' d' code other}

theorem every_trace (same : Comparable c c')
    (g : Entry auth c) (g' : Entry auth c')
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
    cases part <;> simp only [localTrace,opener,closer,same.start]
  | distances pos =>
    cases first with
    | @distances _ u _ _ _ cand h arg here lhs rhs en run =>
      cases second with
      | @distances _ u' _ _ _ cand' h' arg' here' lhs' rhs' en' run' =>
        have id := Option.some.inj (here.symm.trans here')
        subst cand'
        have pub : LookupDistances.X86_64.SamePublic u u' := by
          refine ⟨(h.pc.trans ((congrArg (fun z => childPC z .lookup_distances) same.start).trans h'.pc.symm)),(h.sp.trans h'.sp.symm),(h.back.trans ((congrArg (fun z => sitePC z 43) same.start).trans h'.back.symm)),
              arg.bases.1.trans arg'.bases.1.symm,arg.bases.2.trans arg'.bases.2.symm,?_⟩
          intro k hk
          rw [arg.bases.1,arg.bases.2,arg'.bases.1,arg'.bases.2]
          exact ⟨(identity_word lhs k hk).trans (identity_word lhs' k hk).symm,
            (identity_word rhs k hk).trans (identity_word rhs' k hk).symm⟩
        have eq := X86_64.discv5_lookup_distances.equal.publicTrace _ _ u u' _ _ _ _ en en' pub run run'
        rw [eq,same.start]
  | request pos trial prior =>
    cases first with
    | @request _ u _ _ _ _ _ h vacant current en run =>
      cases second with
      | @request _ u' _ _ _ _ _ h' vacant' current' en' run' =>
        have pub := request_public same mem h vacant current h' vacant' current'
        have eq := X86_64.discv5_request_start.equal.publicTrace
          l _ _ _ (loan l code) u u' auth auth (c.request pos trial prior u) (c'.request pos trial prior u') en en' pub _ _ _ _ run run'
        rw [eq,same.start]
  | done =>
    cases first with
    | @done _ u _ _ h facts en run _ =>
      cases second with
      | @done _ u' _ _ h' facts' en' run' _ =>
        have pub : EmitDone.X86_64.SamePublic u u' :=
          ⟨(h.pc.trans ((congrArg (fun z => childPC z .emit_done) same.start).trans h'.pc.symm)),(h.sp.trans h'.sp.symm),(h.back.trans ((congrArg (fun z => sitePC z 67) same.start).trans h'.back.symm)),
              facts.target.trans facts'.target.symm,facts.field.trans facts'.field.symm,
              facts.buffer.trans facts'.buffer.symm,facts.capacity.trans facts'.capacity.symm,
              facts.count.trans facts'.count.symm⟩
        have eq := X86_64.discv5_emit_done.equal.publicTrace _ _ u u' _ _ _ _ en en' pub run run'
        rw [eq,same.start]

end Discv5.LookupAdvance.X86_64
