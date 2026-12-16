import ImportedProofs.Discv5SendMessage.X86_64Compare

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}


variable {k : Input} {c : Context l i code} {f : Context l k code} {initial other : Cpu}
    {e e' : Event}

theorem draw_trace {d next} (same : Comparable c f initial other)
    (left : Observed c initial (.draw d next) e) (right : Observed f other (.draw d next) e') :
    e = e' := by
  cases left with
  | @draw _ a _ _ _ _ call _ step =>
    cases right with
    | @draw _ b _ _ _ _ call' _ step' =>
      cases step with
      | @random _ _ events entry run =>
        cases step' with
        | @random _ _ events' entry' run' =>
          rw [← same.start] at call'
          rw [← same.base,← same.links] at entry' run'
          have dest := call.dest.trans call'.dest.symm
          have size : a.regs.get .rdx = b.regs.get .rdx :=
            BitVec.eq_of_toNat_eq (congrArg Crypto.Baseline.Region.bytes dest)
          have pub : Random.X86_64.PublicInputs a b :=
            ⟨call.arg.trans call'.arg.symm,congrArg Crypto.Baseline.Region.base dest,size,
             call.sp.trans call'.sp.symm,call.link.trans call'.link.symm⟩
          exact congrArg Event.random (X86_64.discv5_random.equal.publicTrace
            _ _ _ _ _ _ _ _ _ _ _ entry entry' pub run run').1

end Discv5.SendMessage.X86_64
