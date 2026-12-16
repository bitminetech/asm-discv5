import ImportedProofs.Discv5SendMessage.RISCV64Compare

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


variable {k : Input} {c : Context p l i code} {f : Context p l k code} {initial other : Machine}
    {e e' : Event}

theorem draw_trace {d next} (same : Comparable c f initial other)
    (left : Observed c initial (.draw d next) e) (right : Observed f other (.draw d next) e') :
    e = e' := by
  cases left with
  | @draw _ a _ _ _ _ call _ step =>
    cases right with
    | @draw _ b _ _ _ _ call' _ step' =>
      cases step with
      | @random _ _ events cpu entry run _ =>
        cases step' with
        | @random _ _ events' cpu' entry' run' _ =>
          rw [← same.start] at call'
          have pub : Random.RISCV64.SamePublic cpu cpu' := by
            constructor
            · exact Option.some.inj ((entry.entry.view.regs.gprs 2).symm.trans
                ((congrArg (fun x => Option.map id x) (call.sp.trans call'.sp.symm)).trans
                  (entry'.entry.view.regs.gprs 2)))
            · exact Option.some.inj ((entry.entry.view.regs.gprs 10).symm.trans
                ((congrArg (fun x => Option.map id x) (call.arg.trans call'.arg.symm)).trans
                  (entry'.entry.view.regs.gprs 10)))
            · exact Option.some.inj ((entry.entry.view.regs.gprs 11).symm.trans
                ((congrArg (fun x => Option.map id x) (call.dest.trans call'.dest.symm)).trans
                  (entry'.entry.view.regs.gprs 11)))
            · exact Option.some.inj ((entry.entry.view.regs.gprs 12).symm.trans
                ((congrArg (fun x => Option.map id x) (call.len.trans call'.len.symm)).trans
                  (entry'.entry.view.regs.gprs 12)))
            · exact Option.some.inj ((entry.entry.view.regs.gprs 1).symm.trans
                ((congrArg (fun x => Option.map id x) (call.link.trans call'.link.symm)).trans
                  (entry'.entry.view.regs.gprs 1)))
          rw [← same.links] at run' ⊢
          have traces := run.native.public run'.native pub
          have length := (pub.start (linked := c.bind.linked)).length
          rw [Random.RISCV64.ticks,Random.RISCV64.ticks,length,traces]

end Discv5.SendMessage.RISCV64
