import ImportedProofs.Discv5OnMessagePacket.RISCV64Launch
import ImportedProofs.Discv5OnMessagePacket.MintFrame
import Requirements.Discv5ChallengeNewRISCV64
import ImportedProofs.Discv5PacketEncode.RISCV64Span

namespace Discv5.OnMessagePacket.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open Discv5.ChallengeNew.RISCV64
open SendMessage (Layout)

set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

variable {l : Layout} {i : Input} {p : Placement} {s t : Machine} {j : Nat}

theorem create_args (args : Arguments l.scratch.base (challengeSlot l j).base s .create)
    (data : ChallengeView l i (afterProbe i) (ramView p s)) :
    scratch s = l.scratch.base ∧ ChallengeNew.RISCV64.challenge s = (challengeSlot l j).base ∧
    root p s = l.state := by
  simp only [Arguments,actual,Port.arguments,List.length_cons,List.length_nil,List.take_succ_cons,
    List.take_zero,List.map_cons,List.map_nil,List.cons.injEq,and_true] at args
  have work : scratch s = l.scratch.base := by rw [scratch,Discv5.LogDistance.RISCV64.pointer,args.1]; rfl
  refine ⟨work,?_,?_⟩
  · rw [ChallengeNew.RISCV64.challenge,Discv5.LogDistance.RISCV64.rightPointer,args.2]; rfl
  · rw [root,rootAddress,work,← view_word]
    exact data.state

theorem create_input (work : scratch s = l.scratch.base) (state : root p s = l.state) :
    input p s = nativeMint l (ramView p s) := by
  unfold input senderAddress endpointAddress clockAddress nonceAddress nodeAddress tableAddress
    keyAddress counterAddress NodeFind.RISCV64.slotAddress
  simp only [work,state,← view_word]
  rfl

theorem create_record (args : Arguments l.scratch.base (challengeSlot l j).base s .create)
    (data : ChallengeView l i (afterProbe i) (ramView p s))
    (source : MintSource l i (ramView p s)) (endpoint : i.endpoint.wellFormed)
    (result : functional p s t) :
    Recorded (ramView p t).read8 (challengeSlot l j).base (fresh i) ∧
    (ramView p t).read64 ((challengeSlot l j).base + 64) = i.now+1 ∧
    (ramView p t).read64 (l.state + 144) = i.counter+2 := by
  obtain ⟨work,slot,state⟩ := create_args args data
  have eq := create_input work state
  unfold functional at result
  rw [eq,source.matches data] at result
  obtain ⟨sender,dest,sent,body,counter⟩ := result
  rw [slot] at sender dest
  rw [sentAddress,slot,← view_word] at sent
  rw [clearAddress,slot] at body
  rw [counterAddress,state,← view_word] at counter
  exact ⟨issued_record endpoint ⟨sender,dest,body⟩,sent,counter⟩

end Discv5.OnMessagePacket.RISCV64
