import ImportedProofs.Discv5LookupAdvance.X86_64Boot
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

def Retained (l : Layout) (code : Address → Prop) (m n : Arm64.Memory) :=
  ∀ q, loan l code q → (∀ k < 8, q ≠ (outer l).base + BitVec.ofNat 64 k) →
    n.read8 q = m.read8 q

structure Pinned (l : Layout) (i : Input) (code : Address → Prop) (initial : Cpu) (next : Address) (s : Cpu) : Prop where
  pc : s.rip = next
  sp : s.regs.rsp-8#64 = level l
  work : s.regs.r15 = l.scratch.base
  fixed : fixedRegs s = fixedRegs initial
  live : s.ms = none
  frame : Retained l code (byteView (frameState initial).mem) (byteView s.mem)
  lookup : s.regs.rbx = (lookupArea l i.lookup).base

structure Indexed (l : Layout) (i : Input) (code : Address → Prop) (initial : Cpu) (next : Address) (s : Cpu) : Prop extends
    Pinned l i code initial next s where
  tag : s.mem.readSize .q s.regs.rsp = BitVec.ofNat 64 i.lookup.val

structure Counting (l : Layout) (i : Input) (code : Address → Prop) (initial : Cpu) (pos total : Nat) (s : Cpu) : Prop extends
    Indexed l i code initial (sitePC initial.rip 21) s where
  posReg : s.regs.r12 = (BitVec.ofNat 64 pos)
  totalReg : s.regs.rbp = (BitVec.ofNat 64 total)

structure Searching (l : Layout) (i : Input) (code : Address → Prop) (initial : Cpu) (pos : Nat) (pr : Progress) (next : Address) (s : Cpu) : Prop extends
    Indexed l i code initial next s where
  posReg : s.regs.r12 = (BitVec.ofNat 64 pos)
  totalReg : s.regs.rbp = (BitVec.ofNat 64 pr.pending)
  heldReg : s.regs.r14 = (BitVec.ofNat 64 pr.held)

structure Focus (l : Layout) (i : Input) (code : Address → Prop) (initial : Cpu) (r : Fin 16) (pr : Progress) (next : Address) (s : Cpu) : Prop extends
    Searching l i code initial r.val pr next s where
  atNode : s.regs.r13 = (candidateArea l i.lookup r).base

end Discv5.LookupAdvance.X86_64
