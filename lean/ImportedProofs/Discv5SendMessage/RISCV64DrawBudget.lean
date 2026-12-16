import ImportedProofs.Discv5SendMessage.RISCV64Labels

namespace Discv5.SendMessage.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {p : Placement} {s : Machine} {j : Nat} {code : Address → Prop}


def Event.steps : Event → Nat
  | .body tr => tr.length
  | .random n _ => n
  | .copy tr => tr.length
  | .find tr => tr.length
  | .storeBE tr => tr.length
  | .encode tr => tr.instructions
  | .send tr => tr.length

open Discv5.Random.RISCV64

def drawBound (c : Context p l i code) (d : DrawSite) : Nat :=
  (entryBlock c.bind.linked).length + loopBudget d.size +
    (restoreBlock c.bind.linked ++ [returnSite]).length

variable {c : Context p l i code} {initial : Machine}

theorem draw_budget {d next e} (h : Observed c initial (.draw d next) e) :
    e.steps ≤ drawBound c d := by
  cases h with
  | @draw s child t _ _ _ call _ step =>
    cases step with
    | @random _ _ events cpu entry run _ =>
      have reg : child.regs.get? .x12 = some (cpu.reg 12) := by
        simpa only [Option.map_id] using (show (child.regs.get? .x12).map id = _ from entry.entry.view.regs.gprs 12)
      have arg := Option.some.inj (reg.symm.trans call.len)
      have cnt : remaining (entered c.bind.linked cpu) = d.size := by
        have len : (entered c.bind.linked cpu).reg 19#5 = cpu.reg 12 :=
          (entry_registers c.bind.linked cpu).2.2.2.1
        rw [remaining,len,arg,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := (draw_size d).2.1; omega)]
      rw [Event.steps,ticks,cnt]
      exact Nat.le_refl _

end Discv5.SendMessage.RISCV64
