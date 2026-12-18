import ImportedProofs.Discv5OnMessagePacket.X86_64Launch
import ImportedProofs.Discv5OnMessagePacket.MintFrame
import Requirements.Discv5ChallengeNewX86_64
import ImportedProofs.Discv5PacketEncode.X86_64Views

namespace Discv5.OnMessagePacket.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open Discv5.ChallengeNew.X86_64
open SendMessage (Layout)

set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

variable {l : Layout} {i : Input} {s t : Cpu} {j : Nat}

theorem create_args (args : Arguments l.scratch.base (challengeSlot l j).base s .create)
    (data : ChallengeView l i (afterProbe i) (byteView s.mem)) :
    scratch s = l.scratch.base ∧ ChallengeNew.X86_64.challenge s = (challengeSlot l j).base ∧
    root s = l.state := by
  simp only [Arguments,actual,Port.arguments,List.length_cons,List.length_nil,List.take_succ_cons,
    List.take_zero,List.map_cons,List.map_nil,List.cons.injEq,Option.some.injEq,and_true] at args
  have work : scratch s = l.scratch.base := by exact args.1
  refine ⟨work,?_,?_⟩
  · exact args.2
  · rw [root,rootAddress,work,byteView_read64]
    exact data.state

theorem create_input (work : scratch s = l.scratch.base) (state : root s = l.state) :
    input s = nativeMint l (byteView s.mem) := by
  unfold input senderAddress endpointAddress clockAddress nonceAddress nodeAddress tableAddress
    keyAddress counterAddress NodeFind.X86_64.slotAddress
  simp only [work,state,byteView_read64]
  rfl

theorem create_record (args : Arguments l.scratch.base (challengeSlot l j).base s .create)
    (data : ChallengeView l i (afterProbe i) (byteView s.mem))
    (source : MintSource l i (byteView s.mem)) (endpoint : i.endpoint.wellFormed)
    (result : functional s t) :
    Recorded (byteView t.mem).read8 (challengeSlot l j).base (fresh i) ∧
    (byteView t.mem).read64 ((challengeSlot l j).base + 64) = i.now+1 ∧
    (byteView t.mem).read64 (l.state + 144) = i.counter+2 := by
  obtain ⟨work,slot,state⟩ := create_args args data
  have eq := create_input work state
  unfold functional at result
  rw [eq,source.matches data] at result
  obtain ⟨sender,dest,sent,body,counter⟩ := result
  rw [slot] at sender dest
  rw [sentAddress,slot,byteView_read64] at sent
  rw [clearAddress,slot] at body
  rw [counterAddress,state,byteView_read64] at counter
  exact ⟨issued_record endpoint ⟨sender,dest,body⟩,sent,counter⟩

end Discv5.OnMessagePacket.X86_64
