import ImportedProofs.Discv5NodesPack.ARM64Rules

namespace Discv5.NodesPack.ARM64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}


open PacketEncode.ARM64 (fixedRegs)

variable {n k : Nat} {j : Site} {R : Request} {I : Input}
variable {c : Driver l code R I}
variable {K : Input} {c' : Driver l code R K} {other : State}
open Discv5.Bucket.ARM64 (saveTrace)

structure Comparable (flag : Word) (c : Driver l code R I) (d : Driver l code R K)
    (initial other : State) : Prop where
  choices : ∀ n g, (.emit n g) ∈ script flag R →
    SendMessage.PublicChoice (feed I R n) (feed K R n) ∧ (c n).bind = (d n).bind
  start : initial.pc = other.pc
  stack : initial.sp = other.sp

theorem local_trace (same : Comparable flag c c' initial other) :
    (startTrace initial) = (startTrace other) ∧
    (finishTrace initial) = (finishTrace other) := by
  have ptr := same.stack
  simp only [startTrace,setupTrace,saveTrace,finishTrace,restoreTrace,restoreAccess,privateSP,
    stack,ptr,same.start,and_self]

theorem every_trace (same : Comparable flag c c' initial other)
    (h : Entry c initial flag) (h' : Entry c' other flag)
    {es fs t t'} (lrun : Execution c initial flag es t) (rrun : Execution c' other flag fs t') :
    es = fs := by
  have a := (h.complete.2 _ _ lrun).1
  have d := (h'.complete.2 _ _ rrun).1
  obtain ⟨opener,closer⟩ := local_trace same
  apply a.agree d
  intro op mem s e v s' e' v' first second
  cases first with
  | @body s t part stable =>
    cases second
    cases part <;> simp only [localTrace,opener,closer,same.start]
  | @inspect s u v t j rec1 ok ys _ _ left en pc1 back _ run =>
    cases second with
    | @inspect _ u' _ _ _ _ _ ys' _ _ right en' pc2 back' _ run' =>
      have pub : Discv5.Requirements.ResultRecord.ARM64.PublicEq u u' := by
        refine ⟨pc1.trans ((congrArg (fun z => childPC z .record) same.start).trans pc2.symm),left.selector.trans right.selector.symm,?_,
          fun _ => ⟨left.work.trans right.work.symm,left.state.trans right.state.symm⟩⟩
        rw [back,back',same.start]
      have tr := links.record.publicTrace _ _ _ _ _ _ en en' pub run run'
      rw [tr]
      simp only [recordTrace,continueTrace,same.start]
  | @send s u t n g ys _ en target frame run =>
    cases second with
    | @send _ u' _ _ _ ys' _ en' target' frame' run' =>
      obtain ⟨choices,bind⟩ := same.choices _ _ mem
      have pub : NodesSend.ARM64.Comparable (c n) (c' n) u u' :=
        ⟨choices,bind,target.trans ((congrArg (fun z => childPC z .send) same.start).trans target'.symm),
          frame.trans frame'.symm⟩
      have tr := links.send.publicTrace l _ _ g (loan l code) (c n) (c' n) u u' en en' pub _ _ _ _ run run'
      rw [tr]
      simp only [emitTrace,same.start]

end Discv5.NodesPack.ARM64
