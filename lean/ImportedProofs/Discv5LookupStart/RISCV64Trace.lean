import ImportedProofs.Discv5LookupStart.RISCV64Match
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

variable {book' : Directory} {d' : SendMessage.Input} {other s' t' u u' : Machine}
variable {c' : Driver p base l i book' d' code other}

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
  | done =>
    cases first with
    | @done _ u _ _ h _ facts en run =>
      cases second with
      | @done _ u' _ _ h' _ facts' en' run' =>
        have pub : EmitDone.RISCV64.SamePublic p p u u' :=
          ⟨(by rw [stackPointer,stackPointer,h.sp,h'.sp]),(h.back.trans h'.back.symm),facts.scratch.trans facts'.scratch.symm,
              facts.target.trans (same.target.trans facts'.target.symm),
              facts.buffer.trans facts'.buffer.symm,facts.capacity.trans facts'.capacity.symm,
              facts.count.trans facts'.count.symm⟩
        have eq := RISCV64.discv5_emit_done.equal.publicTrace p p _ _ u u' _ _ _ _ _ en en' pub run run'
        rw [eq]

  | clear k =>
    cases first with
    | @clear _ u _ _ _ h arg en run =>
      cases second with
      | @clear _ u' _ _ _ h' arg' en' run' =>
        have pub : Zero.RISCV64.PublicEq u u' :=
          ⟨arg.dest.1.trans arg'.dest.1.symm,(by rw [Zero.RISCV64.count,Zero.RISCV64.count,arg.second,arg'.second]),(h.back.trans h'.back.symm),h.sp.trans h'.sp.symm⟩
        have eq := RISCV64.discv5_zero.equal.publicTrace _ _ _ _ _ _ _ _ _ en en' pub run run'
        rw [eq]
  | copy k =>
    cases first with
    | @copy _ u _ _ _ h arg en run =>
      cases second with
      | @copy _ u' _ _ _ h' arg' en' run' =>
        have pub : Copy.RISCV64.SamePublic u u' :=
          ⟨(by rw [Copy.RISCV64.pointer,Copy.RISCV64.pointer,arg.first,arg'.first]),
            (by rw [Copy.RISCV64.sourcePointer,Copy.RISCV64.sourcePointer,arg.second,arg'.second,same.target]),
            (by rw [Copy.RISCV64.count,Copy.RISCV64.count,arg.third,arg'.third]),
            h.sp.trans h'.sp.symm,(h.back.trans h'.back.symm)⟩
        have eq := (RISCV64.discv5_copy.equal.publicTrace _ _ _ _ _ _ _ _ en en' pub run run').1
        rw [eq]
  | insert k n =>
    cases first with
    | insert h _ small hit loans data en run =>
      cases second with
      | insert h' _ _ _ loans' data' en' run' =>
        have pub := insert_public same small hit h h' loans loans' data data'
        have eq := RISCV64.discv5_candidate_insert.equal.publicTrace _ _ _ _ _ _ _ _ _ en en' pub run run'
        rw [eq]
  | advance k =>
    cases first with
    | @advance _ u _ _ _ h _ data change en run =>
      cases second with
      | @advance _ u' _ _ _ h' _ _ change' en' run' =>
        have pub := launch_public same g.origin g'.origin data.hit h h' change change'
        have eq := RISCV64.discv5_lookup_advance.equal.publicTrace
          p (childPC base .lookup_advance) l _ _ _ _ _ (borrow l code) u u' (c.advance k u) (c'.advance k u')
          en en' pub _ _ _ _ run run'
        rw [eq]
end Discv5.LookupStart.RISCV64
