import ImportedProofs.Discv5OnMessagePacket.X86_64Launch
import ImportedProofs.Discv5OnMessagePacket.Challenge
import Requirements.Discv5ChallengeFindX86_64
import ImportedProofs.Discv5PacketEncode.X86_64Views

namespace Discv5.OnMessagePacket.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open Discv5.ChallengeFind.X86_64
open SendMessage (Layout)

set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

variable {l : Layout} {i : Input} {pass : Pass} {s : Cpu} {slot : Address}

theorem challenge_args (a : Arguments l.scratch.base slot s pass.port) :
    s.regs.rdi = l.scratch.base ∧
    s.regs.rsi = l.scratch.base+176 ∧
    s.regs.rdx = l.scratch.base+32 ∧
    s.regs.rcx = pass.flag := by
  cases pass <;>
    simp only [Arguments,actual,Pass.port,Port.arguments,List.length_cons,List.length_nil,
      List.take_succ_cons,List.take_zero,List.map_cons,List.map_nil,List.cons.injEq,
      Option.some.injEq,and_true] at a <;> exact a

theorem challenge_map (a : Arguments l.scratch.base slot s pass.port)
    (b : ChallengeView l i (pass.slots i) (byteView s.mem)) :
    s.regs.rdi = l.scratch.base ∧ needle s = l.scratch.base+176 ∧
    endpoint s = l.scratch.base+32 ∧ s.mem.readSize .q (context s) = l.state ∧
    table s = (challengeTable l).base ∧
    (∀ k, slotAddress (table s) k = (challengeSlot l k).base) ∧
    (∀ k, slotData s k = memorySlot (byteView s.mem) (challengeSlot l k).base) ∧
    ChallengeFind.reference (slotData s) (request s) (endpointBytes s) (clock s) (ChallengeFind.X86_64.any s) = pass.result i := by
  obtain ⟨r0,r1,r2,r3⟩ := challenge_args a
  have work : s.regs.rdi = l.scratch.base := r0
  have sender : needle s = l.scratch.base+176 := r1
  have address : endpoint s = l.scratch.base+32 := r2
  have use : ChallengeFind.X86_64.any s = pass.flag := r3
  have state : s.mem.readSize .q (context s) = l.state := by
    rw [context,work,byteView_read64]
    exact b.state
  have now : clock s = i.now := by
    rw [clock,clockAddress,work,byteView_read64]
    exact b.clock
  have tab : table s = (challengeTable l).base := by
    rw [table,state]
    rfl
  have slotEq (k : Nat) : slotAddress (table s) k = (challengeSlot l k).base := by
    rw [tab]
    rfl
  have cell (k : Nat) : slotData s k = memorySlot (byteView s.mem) (challengeSlot l k).base := by
    unfold slotData
    rw [slotEq]
    dsimp only [memorySlot]
    rw [byteView_read64,BitVec.add_zero]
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
    (b : ChallengeView l i (pass.slots i) (byteView s.mem)) :
    resultAddress s = choice l (pass.result i) ∧
    ∀ k < 32,
      (if k ∈ (ChallengeFind.reference (slotData s) (request s) (endpointBytes s) (clock s) (ChallengeFind.X86_64.any s)).cleared then 0 else
        (slotData s k).sent) = pass.sent i k := by
  obtain ⟨_,_,_,_,_,addr,cell,ref⟩ := challenge_map a b
  constructor
  · rw [resultAddress,ref,funext addr]
    rfl
  · intro k bound
    rw [ref,cell,(b.table k bound).sent]
    rfl

end Discv5.OnMessagePacket.X86_64
