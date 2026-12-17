import ImportedProofs.Discv5NodesPack.ARM64Leave

namespace Discv5.NodesPack.ARM64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}


open PacketEncode.ARM64 (fixedRegs)

variable {n k : Nat} {j : Site} {R : Request} {I : Input}

structure Visit (l : Layout) (code : Address → Prop) (initial : State) (flag : Word)
    (r : Request) (i : Input) (k n : Nat) (rec : Record) (s u : State) : Prop where
  args : RecordArgs l rec u
  target : u.pc = childPC initial.pc .record
  back : Discv5.Model.ResultRecord.ARM64.link u = sitePC initial.pc 22
  regs : Registers l initial flag r (ix r k) (num n) u
  mem : Storage l code initial r i u
  start : u.readReg64 (.gpr 24) = r.lo
  used : u.readReg64 (.gpr 25) = bytes r k
  same : Unchanged l s.mem u.mem

variable {rec : Record} {u : State}

theorem Visit.returned (w : Visit l code initial flag r i k n rec s u)
    (en : Discv5.Requirements.ResultRecord.ARM64.Entry u) {xs} (body : Discv5.Requirements.ResultRecord.ARM64.Completed u t xs) :
    Group l code initial flag r i k n 22 t ∧ t.readReg64 (.gpr 1) = rec.size ∧
    Unchanged l s.mem t.mem := by
  have h := w.regs
  have len := (w.args.returned en body).2
  have abi := links.record.abi u t xs en body
  have eq := abi.2.1.ambientEq
  have mm := congrArg State.mem eq
  change t.mem = u.mem at mm
  have v := congrArg State.vregs eq
  have f := congrArg State.fpsr eq
  have y := congrArg State.tpidrEl0 eq
  have keep := abi.2.1.registers
  have fx : fixedRegs t = fixedRegs u :=
    Prod.ext v (Prod.ext f
      (Prod.ext y (keep 18 (by unfold Discv5.Model.ResultRecord.ARM64.clobbered; decide))))
  refine ⟨⟨⟨abi.1.trans w.back,
    ⟨(keep 28 (by unfold Discv5.Model.ResultRecord.ARM64.clobbered; decide)).trans h.work,
      (keep 22 (by unfold Discv5.Model.ResultRecord.ARM64.clobbered; decide)).trans h.idx,
      (keep 19 (by unfold Discv5.Model.ResultRecord.ARM64.clobbered; decide)).trans h.limit,
      (keep 20 (by unfold Discv5.Model.ResultRecord.ARM64.clobbered; decide)).trans h.mode,
      (keep 21 (by unfold Discv5.Model.ResultRecord.ARM64.clobbered; decide)).trans h.total,
      (keep 23 (by unfold Discv5.Model.ResultRecord.ARM64.clobbered; decide)).trans h.packets,
      fx.trans h.fixed,abi.2.2.trans w.args.sp,(congrArg State.status eq).trans w.args.live⟩,
    w.mem.copy mm⟩,(keep 24 (by unfold Discv5.Model.ResultRecord.ARM64.clobbered; decide)).trans w.start,(keep 25 (by unfold Discv5.Model.ResultRecord.ARM64.clobbered; decide)).trans w.used⟩,len,?_⟩
  rw [mm]
  exact w.same

end Discv5.NodesPack.ARM64
