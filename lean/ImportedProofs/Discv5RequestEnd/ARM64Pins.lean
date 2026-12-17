import ImportedProofs.Discv5RequestEnd.ARM64Start
namespace Discv5.RequestEnd.ARM64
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

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

def Retained (l : Layout) (code : Address → Prop) (m n : Arm64.Memory) :=
  ∀ q, borrow l code q → n.read8 q = m.read8 q

structure Pinned (l : Layout) (code : Address → Prop) (initial : State) (next : Address) (s : State) : Prop where
  pc : s.pc = next
  sp : s.sp = top l
  work : s.readReg64 (.gpr 28) = l.scratch.base
  fixed : fixedRegs s = fixedRegs initial
  live : s.status = .Running
  frame : Retained l code (pushed initial 6).mem s.mem
  target : s.readReg64 (.gpr 19) = (source initial)
  status : s.readReg64 (.gpr 20) = (statusArg initial)

structure Located (l : Layout) (code : Address → Prop) (initial : State) (ptr next : Address) (s : State) : Prop extends
    Pinned l code initial next s where
  loc : s.readReg64 (.gpr 22) = ptr

end Discv5.RequestEnd.ARM64
