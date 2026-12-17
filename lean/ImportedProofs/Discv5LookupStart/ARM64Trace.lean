import ImportedProofs.Discv5LookupStart.ARM64Match
namespace Discv5.LookupStart.ARM64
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

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {c : Driver l i book d code initial}

variable {book' : Directory} {d' : SendMessage.Input} {other s' t' u u' : State}
variable {c' : Driver l i book' d' code other}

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
    cases part <;> simp only [localTrace,opener,closer,same.start]
  | done =>
    cases first with
    | @done _ u _ _ h _ facts en run =>
      cases second with
      | @done _ u' _ _ h' _ facts' en' run' =>
        have pub : EmitDone.ARM64.SamePublic u u' :=
          ⟨(h.pc.trans ((congrArg (fun z => childPC z .emit_done) same.start).trans h'.pc.symm)),(h.sp.trans h'.sp.symm),(h.back.trans ((congrArg (fun z => sitePC z 25) same.start).trans h'.back.symm)),
              facts.target.trans (same.target.trans facts'.target.symm),facts.field.trans facts'.field.symm,
              facts.buffer.trans facts'.buffer.symm,facts.capacity.trans facts'.capacity.symm,
              facts.count.trans facts'.count.symm⟩
        have eq := ARM64.discv5_emit_done.equal.publicTrace _ u u' _ _ _ _ en en' pub run run'
        rw [eq,same.start]

  | clear k =>
    cases first with
    | @clear _ u _ _ _ h arg en run =>
      cases second with
      | @clear _ u' _ _ _ h' arg' en' run' =>
        have pub : Zero.ARM64.PublicEq u u' :=
          ⟨(h.pc.trans ((congrArg (fun z => (childPC z .zero)) same.start).trans h'.pc.symm)),
            arg.dest.1.trans arg'.dest.1.symm,
            arg.dest.2.trans arg'.dest.2.symm,
            h.sp.trans h'.sp.symm,
            (h.back.trans ((congrArg (fun z => (sitePC z 29)) same.start).trans h'.back.symm))⟩
        have eq := ARM64.discv5_zero.equal.publicTrace _ _ _ _ _ _ en en' pub run run'
        rw [eq,same.start]
  | copy k =>
    cases first with
    | @copy _ u _ _ _ h arg en run =>
      cases second with
      | @copy _ u' _ _ _ h' arg' en' run' =>
        have pub : Copy.ARM64.PublicEq u u' :=
          ⟨(h.pc.trans ((congrArg (fun z => (childPC z .copy)) same.start).trans h'.pc.symm)),
            arg.first.trans arg'.first.symm,
            arg.second.trans (same.target.trans arg'.second.symm),
            congrArg BitVec.toNat (arg.third.trans arg'.third.symm),
            h.sp.trans h'.sp.symm,
            (h.back.trans ((congrArg (fun z => (sitePC z 33)) same.start).trans h'.back.symm))⟩
        have eq := (ARM64.discv5_copy.equal.publicTrace _ _ _ _ _ _ en en' pub run run').1
        rw [eq,same.start]
  | insert k n =>
    cases first with
    | insert h _ small hit loans data en run =>
      cases second with
      | insert h' _ _ _ loans' data' en' run' =>
        have pub := insert_public same small hit h h' loans loans' data data'
        have eq := ARM64.discv5_candidate_insert.equal.publicTrace _ _ _ _ _ _ en en' pub run run'
        rw [eq,same.start]
  | advance k =>
    cases first with
    | @advance _ u _ _ _ h _ data change en run =>
      cases second with
      | @advance _ u' _ _ _ h' _ _ change' en' run' =>
        have pub := launch_public same g.origin g'.origin data.hit h h' change change'
        have eq := ARM64.discv5_lookup_advance.equal.publicTrace
          l _ _ _ _ _ (borrow l code) u u' (c.advance k u) (c'.advance k u')
          en en' pub _ _ _ _ run run'
        rw [eq,same.start]
end Discv5.LookupStart.ARM64
