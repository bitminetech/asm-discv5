import ImportedProofs.Discv5SendMessage.CommonView
import ImportedProofs.Discv5SendMessage.RISCV64Budget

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

structure Comparable (c : Context p l i code) (f : Context p l k code) (initial other : Machine) : Prop where
  left : Origin c initial
  right : Origin f other
  choices : PublicChoice i k
  base : c.base = f.base
  links : c.bind = f.bind

theorem Comparable.start (same : Comparable c f initial other) :
    c.base = f.base :=
  same.base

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
          rw [← same.base] at entry' path'
          have arg := Option.some.inj ((entry.outputRegister.symm.trans args.1).trans
            (args'.1.symm.trans entry'.outputRegister))
          have src := Option.some.inj ((entry.sourceRegister.symm.trans args.2.1).trans
            (args'.2.1.symm.trans entry'.sourceRegister))
          have n := Option.some.inj ((entry.lengthRegister.symm.trans args.2.2).trans
            (args'.2.2.symm.trans entry'.lengthRegister))
          have ret := Option.some.inj ((entry.linkRegister.symm.trans call.link).trans
            (call'.link.symm.trans entry'.linkRegister))
          have eq : Copy.RISCV64.SamePublic a b :=
            ⟨arg,src,congrArg BitVec.toNat n,call.sp.trans call'.sp.symm,ret⟩
          exact congrArg Event.copy (RISCV64.discv5_copy.equal.publicTrace
            _ _ _ _ _ _ _ _ entry entry' eq path path').1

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
          have arg := Option.some.inj ((entry.outputRegister.symm.trans args.1).trans
            (args'.1.symm.trans entry'.outputRegister))
          have n := Option.some.inj ((entry.lengthRegister.symm.trans args.2.2).trans
            (args'.2.2.symm.trans entry'.lengthRegister))
          have ret := Option.some.inj ((entry.linkRegister.symm.trans call.link).trans
            (call'.link.symm.trans entry'.linkRegister))
          have eq : StoreBE.RISCV64.SamePublic a b :=
            ⟨arg,congrArg BitVec.toNat n,call.sp.trans call'.sp.symm,ret⟩
          exact congrArg Event.storeBE (RISCV64.discv5_store_be.equal.publicTrace
            _ _ _ _ _ _ _ _ entry entry' eq path path').1

end Discv5.SendMessage.RISCV64
