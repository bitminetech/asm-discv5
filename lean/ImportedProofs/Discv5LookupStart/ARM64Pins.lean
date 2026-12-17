import ImportedProofs.Discv5LookupStart.ARM64Boot
namespace Discv5.LookupStart.ARM64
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

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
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

def pointer (l : Layout) (n : Nat) : Address := l.state + BitVec.ofNat 64 (238000+1848*n)

structure Search (l : Layout) (code : Address → Prop) (initial : State) (n : Nat) (next : Address) (s : State) : Prop extends
    Pinned l code initial next s where
  loc : s.readReg64 (.gpr 20) = (pointer l n)
  count : s.readReg64 (.gpr 21) = (BitVec.ofNat 64 (4-n))

structure Selected (l : Layout) (code : Address → Prop) (initial : State) (k : Fin 4) (next : Address) (s : State) : Prop extends
    Pinned l code initial next s where
  loc : s.readReg64 (.gpr 20) = (lookupArea l k).base

structure Scan (l : Layout) (code : Address → Prop) (initial : State) (k : Fin 4) (n : Nat) (next : Address) (s : State) : Prop extends
    Selected l code initial k next s where
  node : s.readReg64 (.gpr 22) = (memberArea l n).base
  count : s.readReg64 (.gpr 23) = (BitVec.ofNat 64 (442-n))

end Discv5.LookupStart.ARM64
