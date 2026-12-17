import ImportedProofs.Discv5RequestEnd.X86_64Boot
namespace Discv5.RequestEnd.X86_64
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

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

structure Travel (s t : Cpu) : Prop where
  sp : t.regs.rsp = s.regs.rsp
  work : t.regs.r15 = s.regs.r15
  fixed : fixedRegs t = fixedRegs s
  live : t.ms = s.ms
  mem : t.mem = s.mem
  target : t.regs.rbx = s.regs.rbx
  status : t.regs.rbp = s.regs.rbp

theorem Travel.pins {q u : Address} (step : Travel s t)
    (h : Pinned l code initial q s) (atPC : t.rip = u) :
    Pinned l code initial u t := by
  refine ⟨atPC,step.sp.trans h.sp,step.work.trans h.work,
    step.fixed.trans h.fixed,step.live.trans h.live,?_,step.target.trans h.target,step.status.trans h.status⟩
  rw [step.mem]
  exact h.frame

theorem Travel.data (step : Travel s t) :
    (byteView t.mem) = (byteView s.mem) := by
  rw [step.mem]

theorem travel_checkPeer (s : Cpu) (base : Address) (v : BitVec 8) :
    Travel s (checkPeerState base v s) ∧
    (checkPeerState base v s).regs.r12 = s.regs.r12 := by
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

theorem travel_lookup (s : Cpu) (base : Address) (v : BitVec 8) :
    Travel s (lookupState base v s) ∧
    (lookupState base v s).regs.r12 = s.regs.r12 := by
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

theorem travel_node_findResult (s : Cpu) (base : Address) (v : Address) :
    Travel s (node_findResultState base v s) ∧
    (node_findResultState base v s).regs.rax = s.regs.rax := by
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

theorem travel_candidate_findResult (s : Cpu) (base : Address) (v : Address) :
    Travel s (candidate_findResultState base v s) ∧
    (candidate_findResultState base v s).regs.rax = s.regs.rax := by
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

theorem travel_status (s : Cpu) (base : Address) (v : Address) :
    Travel s (statusState base v s) ∧
    (statusState base v s).regs.r13 = s.regs.r13 := by
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

theorem travel_active (s : Cpu) (base : Address) (v : Address) :
    Travel s (activeState base v s) ∧
    (activeState base v s).regs.r13 = s.regs.r13 := by
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

end Discv5.RequestEnd.X86_64
