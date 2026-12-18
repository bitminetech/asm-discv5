import ImportedProofs.Discv5OnMessagePacket.Record
import ImportedProofs.Discv5OnMessagePacket.X86_64Pointers
import ImportedProofs.Discv5SendWhoareyouX86_64.Layout

namespace Discv5.OnMessagePacket.X86_64
open X86
open Crypto.X86_64 (byteView)
open SendMessage (Layout)

set_option maxRecDepth 32000
set_option maxHeartbeats 1400000

variable {l : Layout} {s : Cpu} {j : Nat} {c : SendWhoareyou.Challenge}

theorem reply_args {port : Port} (kind : port = .create ∨ port = .send)
    (args : Arguments l.scratch.base (challengeSlot l j).base s port)
    :
    s.regs.rdi = l.scratch.base ∧ s.regs.rsi = (challengeSlot l j).base := by
  have inputs : port.arguments l.scratch.base (challengeSlot l j).base =
      [l.scratch.base,(challengeSlot l j).base] := by
    rcases kind with rfl|rfl <;> rfl
  simp only [Arguments,actual,inputs,List.length_cons,List.length_nil,List.take_succ_cons,
    List.take_zero,List.map_cons,List.map_nil,List.cons.injEq,Option.some.injEq,and_true] at args
  exact args

open SendWhoareyou.X86_64 (readBytes_length readBytes_get)

theorem reply_loan {d : SendMessage.Input} (valid : l.Valid d) (hj : j < 32)
    (arg : s.regs.rsi = (challengeSlot l j).base)
    (record : Recorded (byteView s.mem).read8 (challengeSlot l j).base c)
    : SendWhoareyou.X86_64.ChallengeLoan s c := by
  have region := (challenge_slot valid hj).1
  have slotValid := region.1
  change (Crypto.Baseline.Region.mk (OnMessagePacket.challengeSlot l j).base 136).Valid at slotValid
  rw [← arg] at record slotValid
  refine ⟨slotValid,fun k => record.key k,record.address,record.wellFormed,
    fun k => record.iv k,?_⟩
  apply List.ext_getElem (by rw [readBytes_length,List.length_map,SendWhoareyou.header_size])
  intro k inside _
  have fit : k < 47 := by rwa [readBytes_length] at inside
  rw [readBytes_get _ _ _ _ fit,List.getElem_map]
  exact record.header k (by rwa [SendWhoareyou.header_size])

end Discv5.OnMessagePacket.X86_64
