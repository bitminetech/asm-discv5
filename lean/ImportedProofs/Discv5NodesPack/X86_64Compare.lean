import ImportedProofs.Discv5NodesPack.X86_64Rules

namespace Discv5.NodesPack.X86_64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}


open PacketEncode.X86_64 (fixedRegs)

variable {n k : Nat} {j : Site} {R : Request} {I : Input}
variable {auth : MsgFinish.X86_64.Authority}
variable {c : Driver l code R I}
variable {K : Input} {c' : Driver l code R K} {other : Cpu}
variable {auth' : MsgFinish.X86_64.Authority}
open Discv5.NodeAdd.X86_64 (spillAddress)

structure Comparable (flag : Word) (c : Driver l code R I) (d : Driver l code R K)
    (initial other : Cpu) : Prop where
  choices : ∀ n g, (.emit n g) ∈ script flag R →
    SendMessage.PublicChoice (feed I R n) (feed K R n) ∧ (c n).bind = (d n).bind
  start : initial.rip = other.rip
  stack : initial.regs.rsp = other.regs.rsp

theorem local_trace (same : Comparable flag c c' initial other) :
    (startTrace initial) = (startTrace other) ∧
    (finishTrace initial) = (finishTrace other) := by
  have ptr := same.stack
  have localOp : observe (afterPush initial 6) (instructionAt 6) =
      observe (afterPush other 6) (instructionAt 6) := by
    change Access.mk (initial.rip + BitVec.ofNat 64 offsets[6]!) 4 none none =
      Access.mk (other.rip + BitVec.ofNat 64 offsets[6]!) 4 none none
    rw [same.start]
  rw [startTrace,startTrace,localOp]
  simp only [prologueTrace,prologueEvent,spillAddress,finishTrace,popTrace,popEvent,
    ptr,same.start,and_self]

theorem every_trace (same : Comparable flag c c' initial other)
    (h : Entry auth c initial flag) (h' : Entry auth' c' other flag)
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
    cases part <;> simp only [localTrace,opener,closer,same.start,stack,same.stack]
  | @inspect s u v t j rec1 ok ys _ _ left en pc1 back _ run =>
    cases second with
    | @inspect _ u' _ _ _ _ _ ys' _ _ right en' pc2 back' _ run' =>
      have pub : Discv5.Requirements.ResultRecord.X86_64.PublicEq u u' := by
        refine ⟨pc1.trans ((congrArg (fun z => childPC z .record) same.start).trans pc2.symm),left.selector.trans right.selector.symm,?_,left.sp.trans right.sp.symm,
          fun _ => ⟨left.work.trans right.work.symm,left.state.trans right.state.symm⟩⟩
        rw [back,back',same.start]
      have tr := links.record.publicTrace _ _ _ _ _ _ _ _ en en' pub run run'
      rw [tr]
      simp only [recordTrace,continueTrace,stack,same.stack,same.start]
  | @send s u t n g ys _ en target frame run =>
    cases second with
    | @send _ u' _ _ _ ys' _ en' target' frame' run' =>
      obtain ⟨choices,bind⟩ := same.choices _ _ mem
      have pub : NodesSend.X86_64.Comparable (c n) (c' n) u u' :=
        ⟨choices,bind,target.trans ((congrArg (fun z => childPC z .send) same.start).trans target'.symm),
          frame.trans frame'.symm⟩
      have tr := links.send.publicTrace auth auth' l _ _ g (loan l code) (c n) (c' n) u u' en en' pub _ _ _ _ run run'
      rw [tr]
      simp only [emitTrace,stack,same.stack,same.start]

end Discv5.NodesPack.X86_64
