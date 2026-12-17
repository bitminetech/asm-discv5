import ImportedProofs.Discv5LookupStart.X86_64Boot
namespace Discv5.LookupStart.X86_64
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

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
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

def pointer (l : Layout) (n : Nat) : Address := l.state + BitVec.ofNat 64 (238000+1848*n)

structure Search (l : Layout) (code : Address → Prop) (initial : Cpu) (n : Nat) (next : Address) (s : Cpu) : Prop extends
    Pinned l code initial next s where
  loc : s.regs.rbp = (pointer l n)
  count : s.regs.r12 = (BitVec.ofNat 64 (4-n))

structure Selected (l : Layout) (code : Address → Prop) (initial : Cpu) (k : Fin 4) (next : Address) (s : Cpu) : Prop extends
    Pinned l code initial next s where
  loc : s.regs.rbp = (lookupArea l k).base

structure Scan (l : Layout) (code : Address → Prop) (initial : Cpu) (k : Fin 4) (n : Nat) (next : Address) (s : Cpu) : Prop extends
    Selected l code initial k next s where
  node : s.regs.r13 = (memberArea l n).base
  count : s.regs.r14 = (BitVec.ofNat 64 (442-n))

end Discv5.LookupStart.X86_64
