import ImportedProofs.Discv5OnHandshake.ARM64Back
import ImportedProofs.Discv5OnHandshake.Challenge
import Requirements.Discv5ChallengeFindARM64

namespace Discv5.OnHandshake.ARM64
open Arm64
open Discv5.Baseline
open Discv5.ChallengeFind.ARM64
open SendMessage (Layout)
open OnMessagePacket (challengeSlot challengeTable memorySlot scan_agreement choice)

set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

variable {base : Word} {q : Pointers} {l : Layout} {i : Input} {s : State}

def ChallengeArgs (l : Layout) (s : State) :=
    s.readReg64 .x0 = l.scratch.base ∧
    s.readReg64 .x1 = l.scratch.base+176 ∧
    s.readReg64 .x2 = l.scratch.base+32 ∧
    s.readReg64 (.gpr 3) = 0#64

theorem challenge_args (call : AtChild base l q .probe s) (work : q.work = l.scratch.base) :
    ChallengeArgs l s := by
  have a := call.args.2
  simp only [Arguments,actual,Port.arguments,List.length_cons,List.length_nil,
    List.take_succ_cons,List.take_zero,List.map_cons,List.map_nil,List.cons.injEq,
    Option.some.injEq,and_true,work] at a
  exact a

theorem challenge_map (a : ChallengeArgs l s)
    (b : ChallengeView l i s.mem) :
    s.readReg64 .x0 = l.scratch.base ∧ needle s = l.scratch.base+176 ∧
    endpoint s = l.scratch.base+32 ∧ s.mem.read64 (context s) = l.state ∧
    table s = (challengeTable l).base ∧
    (∀ k, slotAddress (table s) k = (challengeSlot l k).base) ∧
    (∀ k, slotData s k = memorySlot s.mem (challengeSlot l k).base) ∧
    ChallengeFind.reference (slotData s) (request s) (endpointBytes s) (clock s) (ChallengeFind.ARM64.any s) = probe i := by
  obtain ⟨r0,r1,r2,r3⟩ := a
  have work : s.readReg64 .x0 = l.scratch.base := r0
  have sender : needle s = l.scratch.base+176 := r1
  have address : endpoint s = l.scratch.base+32 := r2
  have use : ChallengeFind.ARM64.any s = 0#64 := r3
  have state : s.mem.read64 (context s) = l.state := by
    rw [context,work]
    exact b.state
  have now : clock s = i.now := by
    rw [clock,clockAddress,work]
    exact b.clock
  have tab : table s = (challengeTable l).base := by
    rw [table,state]
    rfl
  have slotEq (k : Nat) : slotAddress (table s) k = (challengeSlot l k).base := by
    rw [tab]
    rfl
  have cell (k : Nat) : slotData s k = memorySlot s.mem (challengeSlot l k).base := by
    unfold slotData readSlot
    rw [slotEq]
    dsimp only [memorySlot]
    rw [BitVec.add_zero]
    rfl
  refine ⟨work,sender,address,state,tab,slotEq,cell,?_⟩
  rw [now,use]
  apply scan_agreement
  · intro k bound
    rw [cell]
    exact b.table k bound
  · intro k bound
    rw [request,sender]
    exact b.sender k bound
  · intro k bound
    rw [endpointBytes,address]
    exact b.endpoint k bound

theorem challenge_result (a : ChallengeArgs l s)
    (b : ChallengeView l i s.mem) :
    resultAddress s = choice l (probe i) ∧
    ∀ k < 32,
      (if k ∈ (ChallengeFind.reference (slotData s) (request s) (endpointBytes s) (clock s) (ChallengeFind.ARM64.any s)).cleared then 0 else
        (slotData s k).sent) = timestamp i k := by
  obtain ⟨_,_,_,_,_,addr,cell,ref⟩ := challenge_map a b
  constructor
  · rw [resultAddress,ref,funext addr]
    rfl
  · intro k bound
    rw [ref,cell,(b.table k bound).sent]
    rfl

end Discv5.OnHandshake.ARM64
