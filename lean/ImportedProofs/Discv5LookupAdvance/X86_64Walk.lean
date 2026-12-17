import ImportedProofs.Discv5LookupAdvance.X86_64Begin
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

structure Travel (s t : Cpu) : Prop where
  sp : t.regs.rsp = s.regs.rsp
  work : t.regs.r15 = s.regs.r15
  fixed : fixedRegs t = fixedRegs s
  live : t.ms = s.ms
  mem : t.mem = s.mem
  lookup : t.regs.rbx = s.regs.rbx
  tag : t.mem.readSize .q t.regs.rsp = s.mem.readSize .q s.regs.rsp

theorem Travel.pins {q u : Address} (step : Travel s t)
    (h : Indexed l i code initial q s) (atPC : t.rip = u) :
    Indexed l i code initial u t := by
  refine ⟨⟨atPC,(congrArg (· - 8#64) step.sp).trans h.sp,step.work.trans h.work,
    step.fixed.trans h.fixed,step.live.trans h.live,?_,step.lookup.trans h.lookup⟩,step.tag.trans h.tag⟩
  rw [step.mem]
  exact h.frame

theorem Travel.data (step : Travel s t) :
    (byteView t.mem) = (byteView s.mem) := by
  rw [step.mem]

theorem Travel.trans {u : Cpu} (x : Travel s t) (y : Travel t u) : Travel s u :=
  ⟨y.sp.trans x.sp,y.work.trans x.work,y.fixed.trans x.fixed,y.live.trans x.live,
    y.mem.trans x.mem,y.lookup.trans x.lookup,y.tag.trans x.tag⟩

theorem next_word (n : Nat) :
    BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n+1) := by
  rw [BitVec.ofNat_add]

theorem node_address (l : Layout) (k : Fin 4) (r : Fin 16) :
    (lookupArea l k).base+BitVec.ofNat 64 (r.val*112)+56 =
      (candidateArea l k r).base := by
  rw [← node_base]
  change (lookupArea l k).base+_+56 = (lookupArea l k).base+BitVec.ofNat 64 (56+112*r.val)
  rw [Nat.add_comm 56,Nat.mul_comm 112,BitVec.ofNat_add,← BitVec.add_assoc]
  rfl

end Discv5.LookupAdvance.X86_64
