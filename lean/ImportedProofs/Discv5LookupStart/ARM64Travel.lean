import ImportedProofs.Discv5LookupStart.ARM64Head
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

structure Travel (s t : State) : Prop where
  sp : t.sp = s.sp
  work : t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28)
  fixed : fixedRegs t = fixedRegs s
  live : t.status = s.status
  mem : t.mem = s.mem
  target : t.readReg64 (.gpr 19) = s.readReg64 (.gpr 19)

theorem Travel.pins {q u : Address} (step : Travel s t)
    (h : Pinned l code initial q s) (atPC : t.pc = u) :
    Pinned l code initial u t := by
  refine ⟨atPC,step.sp.trans h.sp,step.work.trans h.work,
    step.fixed.trans h.fixed,step.live.trans h.live,?_,step.target.trans h.target⟩
  rw [step.mem]
  exact h.frame

theorem Travel.data (step : Travel s t) :
    t.mem = s.mem := by
  rw [step.mem]

theorem travel_activeState (s : State) (base v : Address) :
    Travel s (activeState base v s) ∧
    (activeState base v s).readReg64 (.gpr 20) = s.readReg64 (.gpr 20) ∧
    (activeState base v s).readReg64 (.gpr 21) = s.readReg64 (.gpr 21) := by
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

theorem travel_advanced (s : State) (base v : Address) :
    Travel s (advanced base v s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem travel_marked (s : State) (base : Address) (v : BitVec 8) :
    Travel s (marked base v s) ∧
    (marked base v s).readReg64 (.gpr 20) = s.readReg64 (.gpr 20) ∧
    (marked base v s).readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
    (marked base v s).readReg64 (.gpr 23) = s.readReg64 (.gpr 23) := by
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

theorem travel_stepped (s : State) (base v : Address) :
    Travel s (stepped base v s) ∧
    (stepped base v s).readReg64 (.gpr 20) = s.readReg64 (.gpr 20) := by
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

theorem travel_nodes (s : State) (base v : Address) :
    Travel s (nodes base v s) ∧
    (nodes base v s).readReg64 (.gpr 20) = s.readReg64 (.gpr 20) := by
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

end Discv5.LookupStart.ARM64
