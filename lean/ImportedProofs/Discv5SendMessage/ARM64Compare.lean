import ImportedProofs.Discv5SendMessage.CommonView
import ImportedProofs.Discv5SendMessage.ARM64Budget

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

structure Comparable (c : Context l i code) (f : Context l k code) (initial other : State) : Prop where
  left : Origin c initial
  right : Origin f other
  choices : PublicChoice i k
  base : c.base = f.base
  links : c.bind = f.bind

theorem Comparable.start (same : Comparable c f initial other) :
    initial.pc = other.pc :=
  same.left.base.symm.trans (same.base.trans same.right.base)

theorem copy_trace (same : Comparable c f initial other)
    (left : Observed c initial .copy e) (right : Observed f other .copy e') : e = e' := by
  cases left with
  | @copy _ a _ _ call args run =>
    cases right with
    | @copy _ b _ _ call' args' run' =>
      cases run with
      | copy entry path =>
        cases run' with
        | copy entry' path' =>
          rw [← same.start] at call'
          have eq : Copy.ARM64.PublicEq a b :=
            ⟨call.pc.trans call'.pc.symm,args.1.trans args'.1.symm,args.2.1.trans args'.2.1.symm,
             congrArg BitVec.toNat (args.2.2.trans args'.2.2.symm),call.sp.trans call'.sp.symm,
             call.link.trans call'.link.symm⟩
          exact congrArg Event.copy (ARM64.discv5_copy.equal.publicTrace
            _ _ _ _ _ _ entry entry' eq path path').1

theorem prefix_trace (same : Comparable c f initial other)
    (left : Observed c initial .storeBE e) (right : Observed f other .storeBE e') : e = e' := by
  cases left with
  | @storeBE _ a _ _ _ call args run =>
    cases right with
    | @storeBE _ b _ _ _ call' args' run' =>
      cases run with
      | storeBE entry path =>
        cases run' with
        | storeBE entry' path' =>
          rw [← same.start] at call'
          rw [← same.base] at entry' path'
          have eq : StoreBE.ARM64.SamePublic a b :=
            ⟨args.1.trans args'.1.symm,congrArg BitVec.toNat (args.2.2.trans args'.2.2.symm),
             call.sp.trans call'.sp.symm,call.link.trans call'.link.symm⟩
          exact congrArg Event.storeBE (ARM64.discv5_store_be.equal.publicTrace
            _ _ _ _ _ _ _ _ _ entry entry' eq path path').2.1

end Discv5.SendMessage.ARM64
