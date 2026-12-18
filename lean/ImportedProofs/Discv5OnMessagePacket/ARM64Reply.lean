import ImportedProofs.Discv5OnMessagePacket.Record
import ImportedProofs.Discv5OnMessagePacket.ARM64Pointers
import ImportedProofs.Discv5SendWhoareyouARM64.Layout
import ImportedProofs.Discv5SendWhoareyouARM64.Buffers

namespace Discv5.OnMessagePacket.ARM64
open Arm64
open SendMessage (Layout)

set_option maxRecDepth 32000
set_option maxHeartbeats 1400000

variable {l : Layout} {s : State} {j : Nat} {c : SendWhoareyou.Challenge}

theorem reply_args {port : Port} (kind : port = .create ∨ port = .send)
    (args : Arguments l.scratch.base (challengeSlot l j).base s port)
    :
    s.readReg64 .x0 = l.scratch.base ∧ s.readReg64 .x1 = (challengeSlot l j).base := by
  have inputs : port.arguments l.scratch.base (challengeSlot l j).base =
      [l.scratch.base,(challengeSlot l j).base] := by
    rcases kind with rfl|rfl <;> rfl
  simp only [Arguments,actual,inputs,List.length_cons,List.length_nil,List.take_succ_cons,
    List.take_zero,List.map_cons,List.map_nil,List.cons.injEq,Option.some.injEq,and_true] at args
  exact args

open SendWhoareyou.ARM64 (readBytes_bitvec)

theorem reply_loan {d : SendMessage.Input} (valid : l.Valid d) (hj : j < 32)
    (arg : s.readReg64 .x1 = (challengeSlot l j).base)
    (record : Recorded s.mem.read8 (challengeSlot l j).base c)
    (readable : ∀ q, l.stateArea.Contains q → s.mem.canRead q 1 = true)
    : SendWhoareyou.ARM64.ChallengeLoan s c := by
  have region := (challenge_slot valid hj).1
  have slotValid := region.1
  change (Crypto.Baseline.Region.mk (OnMessagePacket.challengeSlot l j).base 136).Valid at slotValid
  rw [← arg] at record slotValid
  refine ⟨slotValid,fun q h => readable q (region.2 q (by unfold SendWhoareyou.ARM64.slot at h; rw [arg] at h; exact h)),fun k => record.key k,record.wellFormed,record.address,
    fun k => record.iv k,?_⟩
  rw [← SendWhoareyou.header_size c]
  exact readBytes_bitvec _ _ _ record.header

end Discv5.OnMessagePacket.ARM64
