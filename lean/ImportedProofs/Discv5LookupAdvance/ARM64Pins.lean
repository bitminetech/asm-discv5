import ImportedProofs.Discv5LookupAdvance.ARM64Boot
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

def Retained (l : Layout) (code : Address → Prop) (m n : Arm64.Memory) :=
  ∀ q, loan l code q → n.read8 q = m.read8 q

structure Pinned (l : Layout) (i : Input) (code : Address → Prop) (initial : State) (next : Address) (s : State) : Prop where
  pc : s.pc = next
  sp : s.sp = level l
  work : s.readReg64 (.gpr 28) = l.scratch.base
  fixed : fixedRegs s = fixedRegs initial
  live : s.status = .Running
  frame : Retained l code (pushed initial 6).mem s.mem
  lookup : s.readReg64 (.gpr 19) = (lookupArea l i.lookup).base

structure Indexed (l : Layout) (i : Input) (code : Address → Prop) (initial : State) (next : Address) (s : State) : Prop extends
    Pinned l i code initial next s where
  tag : s.readReg64 (.gpr 24) = (BitVec.ofNat 64 i.lookup.val)

structure Counting (l : Layout) (i : Input) (code : Address → Prop) (initial : State) (pos total : Nat) (s : State) : Prop extends
    Indexed l i code initial (sitePC initial.pc 22) s where
  posReg : s.readReg64 (.gpr 21) = (BitVec.ofNat 64 pos)
  totalReg : s.readReg64 (.gpr 20) = (BitVec.ofNat 64 total)

structure Searching (l : Layout) (i : Input) (code : Address → Prop) (initial : State) (pos : Nat) (pr : Progress) (next : Address) (s : State) : Prop extends
    Indexed l i code initial next s where
  posReg : s.readReg64 (.gpr 21) = (BitVec.ofNat 64 pos)
  totalReg : s.readReg64 (.gpr 20) = (BitVec.ofNat 64 pr.pending)
  heldReg : s.readReg64 (.gpr 23) = (BitVec.ofNat 64 pr.held)

structure Focus (l : Layout) (i : Input) (code : Address → Prop) (initial : State) (r : Fin 16) (pr : Progress) (next : Address) (s : State) : Prop extends
    Searching l i code initial r.val pr next s where
  atNode : s.readReg64 (.gpr 22) = (candidateArea l i.lookup r).base

end Discv5.LookupAdvance.ARM64
