import ImportedProofs.Discv5SendMessage.ARM64Compare

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}


variable {k : Input} {c : Context l i code} {f : Context l k code} {initial other : State}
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
          have size : a.readReg64 .x2 = b.readReg64 .x2 :=
            BitVec.eq_of_toNat_eq (congrArg Crypto.Baseline.Region.bytes dest)
          have pub : Random.ARM64.PublicInputs a b :=
            ⟨call.arg.trans call'.arg.symm,congrArg Crypto.Baseline.Region.base dest,size,
             call.sp.trans call'.sp.symm,call.link.trans call'.link.symm⟩
          exact congrArg Event.random (ARM64.discv5_random.equal.publicTrace
            _ _ _ _ _ _ _ _ _ _ entry entry' pub run run').1

end Discv5.SendMessage.ARM64
