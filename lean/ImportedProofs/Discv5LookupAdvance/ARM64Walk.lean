import ImportedProofs.Discv5LookupAdvance.ARM64Begin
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

structure Travel (s t : State) : Prop where
  sp : t.sp = s.sp
  work : t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28)
  fixed : fixedRegs t = fixedRegs s
  live : t.status = s.status
  mem : t.mem = s.mem
  lookup : t.readReg64 (.gpr 19) = s.readReg64 (.gpr 19)
  tag : t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24)

theorem Travel.pins {q u : Address} (step : Travel s t)
    (h : Indexed l i code initial q s) (atPC : t.pc = u) :
    Indexed l i code initial u t := by
  refine ⟨⟨atPC,step.sp.trans h.sp,step.work.trans h.work,
    step.fixed.trans h.fixed,step.live.trans h.live,?_,step.lookup.trans h.lookup⟩,step.tag.trans h.tag⟩
  rw [step.mem]
  exact h.frame

theorem Travel.data (step : Travel s t) :
    t.mem = s.mem := by
  rw [step.mem]

theorem Travel.trans {u : State} (x : Travel s t) (y : Travel t u) : Travel s u :=
  ⟨y.sp.trans x.sp,y.work.trans x.work,y.fixed.trans x.fixed,y.live.trans x.live,
    y.mem.trans x.mem,y.lookup.trans x.lookup,y.tag.trans x.tag⟩

theorem next_word (n : Nat) :
    BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n+1) := by
  rw [BitVec.ofNat_add]

theorem node_address (l : Layout) (k : Fin 4) (r : Fin 16) :
    (lookupArea l k).base+BitVec.ofNat 64 r.val * 112+56 =
      (candidateArea l k r).base := by
  rw [← node_base]
  change (lookupArea l k).base+_+56 = (lookupArea l k).base+BitVec.ofNat 64 (56+112*r.val)
  rw [Nat.add_comm 56,Nat.mul_comm 112,BitVec.ofNat_add,← BitVec.add_assoc,BitVec.ofNat_mul]
  rfl

end Discv5.LookupAdvance.ARM64
