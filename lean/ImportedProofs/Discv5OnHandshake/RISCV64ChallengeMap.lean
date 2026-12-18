import ImportedProofs.Discv5OnHandshake.RISCV64Back
import ImportedProofs.Discv5OnHandshake.Challenge
import Requirements.Discv5ChallengeFindRISCV64
import ImportedProofs.Discv5PacketEncode.RISCV64Span

namespace Discv5.OnHandshake.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open Discv5.ChallengeFind.RISCV64
open SendMessage (Layout)
open OnMessagePacket (challengeSlot challengeTable memorySlot scan_agreement choice)

set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

variable {base : Word} {q : Pointers} {l : Layout} {i : Input} {p : Placement} {s : Machine}

def ChallengeArgs (l : Layout) (s : Machine) :=
    s.regs.get? .x10 = some (l.scratch.base) ∧
    s.regs.get? .x11 = some (l.scratch.base+176) ∧
    s.regs.get? .x12 = some (l.scratch.base+32) ∧
    s.regs.get? .x13 = some (0#64)

theorem challenge_args (call : AtChild base l q .probe s) (work : q.work = l.scratch.base) :
    ChallengeArgs l s := by
  have a := call.args.2
  simp only [Arguments,actual,Port.arguments,List.length_cons,List.length_nil,
    List.take_succ_cons,List.take_zero,List.map_cons,List.map_nil,List.cons.injEq,
    and_true,work] at a
  exact a

theorem challenge_map (a : ChallengeArgs l s)
    (b : ChallengeView l i (ramView p s)) :
    scratch s = l.scratch.base ∧ needle s = l.scratch.base+176 ∧
    endpoint s = l.scratch.base+32 ∧ statePointer p s = l.state ∧
    table p s = (challengeTable l).base ∧
    (∀ k, slotAddress (table p s) k = (challengeSlot l k).base) ∧
    (∀ k, slotData p s k = memorySlot (ramView p s) (challengeSlot l k).base) ∧
    ChallengeFind.reference (slotData p s) (request p s) (endpointBytes p s) (clock p s) (ChallengeFind.RISCV64.any s) = probe i := by
  obtain ⟨r0,r1,r2,r3⟩ := a
  have work : scratch s = l.scratch.base := by rw [scratch,r0]; rfl
  have sender : needle s = l.scratch.base+176 := by rw [needle,r1]; rfl
  have address : endpoint s = l.scratch.base+32 := by rw [endpoint,r2]; rfl
  have use : ChallengeFind.RISCV64.any s = 0#64 := by rw [ChallengeFind.RISCV64.any,r3]; rfl
  have state : statePointer p s = l.state := by
    rw [statePointer,context,work,← view_word]
    exact b.state
  have now : clock p s = i.now := by
    rw [clock,clockAddress,work,← view_word]
    exact b.clock
  have tab : table p s = (challengeTable l).base := by
    rw [table,state]
    rfl
  have slotEq (k : Nat) : slotAddress (table p s) k = (challengeSlot l k).base := by
    rw [tab]
    rfl
  have cell (k : Nat) : slotData p s k = memorySlot (ramView p s) (challengeSlot l k).base := by
    unfold slotData
    rw [slotEq]
    dsimp only [memorySlot]
    rw [← view_word,BitVec.add_zero]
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
    (b : ChallengeView l i (ramView p s)) :
    resultAddress p s = choice l (probe i) ∧
    ∀ k < 32,
      (if k ∈ (referenceResult p s).cleared then 0 else
        (slotData p s k).sent) = timestamp i k := by
  obtain ⟨_,_,_,_,_,addr,cell,ref⟩ := challenge_map a b
  change referenceResult p s = probe i at ref
  constructor
  · rw [resultAddress,ref,funext addr]
    rfl
  · intro k bound
    rw [ref,cell,(b.table k bound).sent]
    rfl

end Discv5.OnHandshake.RISCV64
