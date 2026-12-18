import ImportedProofs.Discv5OnMessagePacket.RISCV64Launch
import ImportedProofs.Discv5OnMessagePacket.Challenge
import Requirements.Discv5ChallengeFindRISCV64
import ImportedProofs.Discv5PacketEncode.RISCV64Span

namespace Discv5.OnMessagePacket.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open Discv5.ChallengeFind.RISCV64
open SendMessage (Layout)

set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

variable {l : Layout} {i : Input} {pass : Pass} {p : Placement} {s : Machine} {slot : Address}

theorem challenge_args (a : Arguments l.scratch.base slot s pass.port) :
    s.regs.get? .x10 = some (l.scratch.base) ∧
    s.regs.get? .x11 = some (l.scratch.base+176) ∧
    s.regs.get? .x12 = some (l.scratch.base+32) ∧
    s.regs.get? .x13 = some (pass.flag) := by
  cases pass <;>
    simp only [Arguments,actual,Pass.port,Port.arguments,List.length_cons,List.length_nil,
      List.take_succ_cons,List.take_zero,List.map_cons,List.map_nil,List.cons.injEq,
      and_true] at a <;> exact a

theorem challenge_map (a : Arguments l.scratch.base slot s pass.port)
    (b : ChallengeView l i (pass.slots i) (ramView p s)) :
    scratch s = l.scratch.base ∧ needle s = l.scratch.base+176 ∧
    endpoint s = l.scratch.base+32 ∧ statePointer p s = l.state ∧
    table p s = (challengeTable l).base ∧
    (∀ k, slotAddress (table p s) k = (challengeSlot l k).base) ∧
    (∀ k, slotData p s k = memorySlot (ramView p s) (challengeSlot l k).base) ∧
    ChallengeFind.reference (slotData p s) (request p s) (endpointBytes p s) (clock p s) (ChallengeFind.RISCV64.any s) = pass.result i := by
  obtain ⟨r0,r1,r2,r3⟩ := challenge_args a
  have work : scratch s = l.scratch.base := by rw [scratch,r0]; rfl
  have sender : needle s = l.scratch.base+176 := by rw [needle,r1]; rfl
  have address : endpoint s = l.scratch.base+32 := by rw [endpoint,r2]; rfl
  have use : ChallengeFind.RISCV64.any s = pass.flag := by rw [ChallengeFind.RISCV64.any,r3]; rfl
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

theorem challenge_result (a : Arguments l.scratch.base slot s pass.port)
    (b : ChallengeView l i (pass.slots i) (ramView p s)) :
    resultAddress p s = choice l (pass.result i) ∧
    ∀ k < 32,
      (if k ∈ (referenceResult p s).cleared then 0 else
        (slotData p s k).sent) = pass.sent i k := by
  obtain ⟨_,_,_,_,_,addr,cell,ref⟩ := challenge_map a b
  change referenceResult p s = pass.result i at ref
  constructor
  · rw [resultAddress,ref,funext addr]
    rfl
  · intro k bound
    rw [ref,cell,(b.table k bound).sent]
    rfl

end Discv5.OnMessagePacket.RISCV64
