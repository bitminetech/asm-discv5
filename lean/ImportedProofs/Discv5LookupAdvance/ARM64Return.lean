import ImportedProofs.Discv5LookupAdvance.ARM64Recover
namespace Discv5.LookupAdvance.ARM64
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

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

open PacketEncode (SameBytes)

structure Returned (initial t : State) : Prop where
  pc : t.pc = continuation initial
  sp : t.sp = initial.sp
  running : t.status = .Running
  saved : ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 30 →
    t.readReg64 (.gpr r) = initial.readReg64 (.gpr r)
  fixed : fixedRegs t = fixedRegs initial

theorem leave (o : Start l i peers d code initial) (e : Pinned l i code initial (sitePC initial.pc 71) t)
    (guard : Guard initial t)
    (read : ∀ q, (stack initial).Contains q → t.mem.canRead q 1 = true) :
    ∃ v, Replay initial.pc (continuation initial) t (finishTrace initial) v ∧ v.mem = t.mem ∧
      Returned initial v ∧ v.readReg64 .x0 = t.readReg64 .x0 := by
  have loaded := o.loaded (e.text o) guard
  have saved : SameBytes (pushed initial 6).mem t.mem (outer l) :=
    ⟨o.envelope.outer_valid,fun q hit => e.frame q (.inr hit)⟩
  have eq : (pushed initial 6).mem = spilled initial := by
    unfold spilled privateSP
    exact (setup_cursor initial).2.2.1
  rw [eq] at saved
  have restore := restore_frame (s := t) o.entry o.parent loaded saved read
  have top := (e.sp).trans o.sp.symm
  have cur : AfterCursor initial 71 t := ⟨e.pc,e.live,restore,top⟩
  obtain ⟨v,path,pc,sp',live,mem,res,regs,r18,machine⟩ := finish o.entry cur
  have platform' := PacketEncode.ARM64.platform_of_kept machine r18
  exact ⟨v,path,mem,⟨pc,sp',live,regs,platform'.trans e.fixed⟩,res⟩

end Discv5.LookupAdvance.ARM64
