import ImportedProofs.Discv5OnNodes.ARM64Start
namespace Discv5.OnNodes.ARM64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {n j : Nat} {q : Address}

def Retained (l : Layout) (code : Address → Prop) (m n : Arm64.Memory) :=
  ∀ q, borrow l code q → n.read8 q = m.read8 q

structure Pinned (l : Layout) (code : Address → Prop) (initial : State) (next : Address) (s : State) : Prop where
  pc : s.pc = next
  sp : s.sp = top l
  work : s.readReg64 (.gpr 28) = l.scratch.base
  fp : s.readReg64 (.gpr 29) = top l
  fixed : fixedRegs s = fixedRegs initial
  live : s.status = .Running
  frame : Retained l code (pushed initial 6).mem s.mem

end Discv5.OnNodes.ARM64
