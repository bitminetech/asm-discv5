import ImportedProofs.Discv5RequestEnd.X86_64Start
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

def Retained (l : Layout) (code : Address → Prop) (m n : Arm64.Memory) :=
  ∀ q, borrow l code q → n.read8 q = m.read8 q

structure Pinned (l : Layout) (code : Address → Prop) (initial : Cpu) (next : Address) (s : Cpu) : Prop where
  pc : s.rip = next
  sp : s.regs.rsp = top l
  work : s.regs.r15 = l.scratch.base
  fixed : fixedRegs s = fixedRegs initial
  live : s.ms = none
  frame : Retained l code (byteView (frameState initial).mem) (byteView s.mem)
  target : s.regs.rbx = (source initial)
  status : s.regs.rbp = (statusArg initial)

structure Located (l : Layout) (code : Address → Prop) (initial : Cpu) (ptr next : Address) (s : Cpu) : Prop extends
    Pinned l code initial next s where
  loc : s.regs.r13 = ptr

end Discv5.RequestEnd.X86_64
