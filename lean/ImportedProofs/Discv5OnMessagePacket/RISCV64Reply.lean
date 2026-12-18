import ImportedProofs.Discv5OnMessagePacket.Record
import ImportedProofs.Discv5OnMessagePacket.RISCV64Pointers
import ImportedProofs.Discv5SendWhoareyouRISCV64.Layout

namespace Discv5.OnMessagePacket.RISCV64
open LeanRV64D
open Crypto.RISCV64 (CPU)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.LogDistance.RISCV64 (Machine)
open SendMessage (Layout)

set_option maxRecDepth 32000
set_option maxHeartbeats 1400000

variable {l : Layout} {s : Machine} {j : Nat} {c : SendWhoareyou.Challenge}
variable {layout : TranslatedMemory} {cpu : CPU}

theorem reply_args {port : Port} (kind : port = .create ∨ port = .send)
    (args : Arguments l.scratch.base (challengeSlot l j).base s port)
    (view : VirtualState layout s cpu) :
    cpu.reg 10 = l.scratch.base ∧ cpu.reg 11 = (challengeSlot l j).base := by
  have inputs : port.arguments l.scratch.base (challengeSlot l j).base =
      [l.scratch.base,(challengeSlot l j).base] := by
    rcases kind with rfl|rfl <;> rfl
  simp only [Arguments,actual,inputs,List.length_cons,List.length_nil,List.take_succ_cons,
    List.take_zero,List.map_cons,List.map_nil,List.cons.injEq,and_true] at args
  obtain ⟨r10,r11⟩ := args
  refine ⟨?_,?_⟩
  · have eq : (s.regs.get? .x10).map id = some (cpu.reg 10) := view.regs.gprs 10
    rw [r10] at eq
    exact Option.some.inj eq.symm
  · have eq : (s.regs.get? .x11).map id = some (cpu.reg 11) := view.regs.gprs 11
    rw [r11] at eq
    exact Option.some.inj eq.symm

open SendWhoareyou.RISCV64 (ChallengeLoan)

theorem reply_loan {d : SendMessage.Input} (valid : l.Valid d) (hj : j < 32)
    (arg : cpu.reg 11 = (challengeSlot l j).base)
    (record : Recorded cpu.mem.read8 (challengeSlot l j).base c)
    : SendWhoareyou.RISCV64.ChallengeLoan cpu c := by
  have region := (challenge_slot valid hj).1
  have slotValid := region.1
  change (Crypto.Baseline.Region.mk (OnMessagePacket.challengeSlot l j).base 136).Valid at slotValid
  rw [← arg] at record slotValid
  refine ⟨slotValid,fun k => record.key k,record.address,record.wellFormed,
    fun k => record.iv k,?_⟩
  intro k hk
  have limit : k < c.headerBytes.length := by rwa [List.size_toArray] at hk
  rw [List.getElem_toArray]
  exact record.header k limit

end Discv5.OnMessagePacket.RISCV64
