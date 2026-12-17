import ImportedProofs.Discv5LookupAdvance.ARM64Point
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

def pendingEvents (base q : Address) (_hit : Bool) :=
  pendingTrace base q

theorem pending_read {acc : Nat} (o : Start l i peers d code initial) (h : Indexed l i code initial (sitePC initial.pc 28) s)
    (node : s.readReg64 (.gpr 22) = (candidateArea l i.lookup j).base) (idx : s.readReg64 (.gpr 21) = (BitVec.ofNat 64 j.val))
    (total : s.readReg64 (.gpr 20) = (BitVec.ofNat 64 acc))
    (flag : s.mem.read64 ((candidateArea l i.lookup j).base+104) = cand.state)
    (guard : Guard initial s)
    (grant : s.mem.canRead ((candidateArea l i.lookup j).base+104) 8 = true) :
    ∃ t, Replay initial.pc (continuation initial) s (pendingEvents initial.pc (candidateArea l i.lookup j).base (asked cand)) t ∧
      Indexed l i code initial (sitePC initial.pc 31) t ∧ t.readReg64 (.gpr 21) = (BitVec.ofNat 64 j.val) ∧
      t.readReg64 (.gpr 20) = (BitVec.ofNat 64 (counted acc cand)) ∧
      t.mem = s.mem ∧ Guard initial t := by
  let u := pendingState initial.pc cand.state s
  obtain ⟨path,cu⟩ := pending_run o.entry (h.toPinned.cursor o guard) node grant flag
  have keep := travel_pendingState s initial.pc cand.state
  refine ⟨u,path,keep.pins h cu.pc,idx,?_,rfl,guard⟩
  change increment cand.state (s.readReg64 (.gpr 20)) = _
  rw [total]
  by_cases hit : cand.state = 1#64
  · simp [increment,counted,asked,hit,next_word]
  · simp [increment,counted,asked,hit]

end Discv5.LookupAdvance.ARM64
