import ImportedProofs.Discv5OnMessagePacket.ARM64Launch
import ImportedProofs.Discv5OnMessagePacket.MintFrame
import Requirements.Discv5ChallengeNewARM64

namespace Discv5.OnMessagePacket.ARM64
open Arm64
open Discv5.Baseline
open Discv5.ChallengeNew.ARM64
open SendMessage (Layout)

set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

variable {l : Layout} {i : Input} {s t : State} {j : Nat}

theorem create_args (args : Arguments l.scratch.base (challengeSlot l j).base s .create)
    (data : ChallengeView l i (afterProbe i) s.mem) :
    scratch s = l.scratch.base ∧ ChallengeNew.ARM64.challenge s = (challengeSlot l j).base ∧
    root s = l.state := by
  simp only [Arguments,actual,Port.arguments,List.length_cons,List.length_nil,List.take_succ_cons,
    List.take_zero,List.map_cons,List.map_nil,List.cons.injEq,Option.some.injEq,and_true] at args
  have work : scratch s = l.scratch.base := by exact args.1
  refine ⟨work,?_,?_⟩
  · exact args.2
  · rw [root,rootAddress,work]
    exact data.state

theorem create_input (work : scratch s = l.scratch.base) (state : root s = l.state) :
    input s = nativeMint l s.mem := by
  unfold input senderAddress endpointAddress clockAddress nonceAddress nodeAddress tableAddress
    keyAddress counterAddress NodeFind.ARM64.readSlot
  simp only [work,state,NodeFind.identifierOffset,BitVec.add_zero]
  rfl

theorem create_record (args : Arguments l.scratch.base (challengeSlot l j).base s .create)
    (data : ChallengeView l i (afterProbe i) s.mem)
    (source : MintSource l i s.mem) (endpoint : i.endpoint.wellFormed)
    (result : Functional s t) :
    Recorded t.mem.read8 (challengeSlot l j).base (fresh i) ∧
    t.mem.read64 ((challengeSlot l j).base + 64) = i.now+1 ∧
    t.mem.read64 (l.state + 144) = i.counter+2 := by
  obtain ⟨work,slot,state⟩ := create_args args data
  have eq := create_input work state
  unfold Functional at result
  rw [eq,source.matches data] at result
  obtain ⟨sender,dest,sent,body,counter⟩ := result
  rw [slot] at sender dest
  rw [sentAddress,slot] at sent
  rw [clearAddress,slot] at body
  rw [counterAddress,state] at counter
  exact ⟨issued_record endpoint ⟨sender,dest,body⟩,sent,counter⟩

end Discv5.OnMessagePacket.ARM64
