import ImportedProofs.Discv5NodesSend.ARM64Call

namespace Discv5.NodesSend.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}

open PacketEncode.ARM64 (fixedRegs)

variable {k : Nat} {a : Id} {rec : Record}

structure Written (l : Layout) (r : Request) (code : Address → Prop)
    (initial : State) (k : Nat) (a : Id) (s : State) : Prop where
  pc : s.pc = sitePC initial.pc 30
  sp : s.sp = level l
  work : s.readReg64 (.gpr 28) = l.scratch.base
  lo : s.readReg64 (.gpr 19) = (index r k)
  hi : s.readReg64 (.gpr 20) = r.hi
  fixed : fixedRegs s = fixedRegs initial
  live : s.status = .Running
  ptr : s.readReg64 .x0 = atField l a.length
  frame : PartialFrame l code r (pushed initial 6).mem s.mem
  stored : Stored s.mem l a

theorem Called.record {xs} (h : Called l r code initial k a 26 s)
    (args : RecordArgs l rec s)
    (entry : Discv5.Requirements.ResultRecord.ARM64.Entry s)
    (run : Discv5.Requirements.ResultRecord.ARM64.Completed s t xs) :
    Here l r code initial k a 26 t := by
  have abi := links.record.abi s t xs entry run
  have eq := abi.2.1.ambientEq
  have mm := congrArg State.mem eq
  change t.mem = s.mem at mm
  have keep := abi.2.1.registers
  have v := congrArg State.vregs eq
  have f := congrArg State.fpsr eq
  have y := congrArg State.tpidrEl0 eq
  have fx : fixedRegs t = fixedRegs s :=
    Prod.ext v (Prod.ext f
      (Prod.ext y (keep 18 (by unfold Discv5.Model.ResultRecord.ARM64.clobbered; decide))))
  refine ⟨⟨(keep 28 (by unfold Discv5.Model.ResultRecord.ARM64.clobbered; decide)).trans h.work,
    (keep 19 (by unfold Discv5.Model.ResultRecord.ARM64.clobbered; decide)).trans h.idx,
    (keep 20 (by unfold Discv5.Model.ResultRecord.ARM64.clobbered; decide)).trans h.limit,
    (keep 23 (by unfold Discv5.Model.ResultRecord.ARM64.clobbered; decide)).trans h.ptr,fx.trans h.fixed,?_,?_⟩,
    abi.1.trans h.back,abi.2.2.trans args.sp,(congrArg State.status eq).trans args.live⟩
  · rw [mm]; exact h.frame
  · rw [mm]; exact h.stored

theorem Called.copy {xs} (o : Start l i r code initial) (h : Called l r code initial k a 30 s)
    (args : CopyArgs l a rec s)
    (space : a.length + rec.bytes.length ≤ (response r).payload.length)
    (entry : Copy.ARM64.Entry s)
    (run : Copy.ARM64.Completed s t xs) :
    Written l r code initial k (a ++ rec.bytes) t := by
  have abi := links.copy.abi s t xs entry run
  obtain ⟨ptr,write⟩ := args.effect (slice o.space space) entry run
  have frame := h.frame.trans (write.frame o.space space)
  have stored := write.stored o.space space h.stored
  have keep (q : BitVec 5) (a : q ≠ 0#5) (b : q ≠ 1#5) (c : q ≠ 2#5) (d : q ≠ 3#5) :
      t.regs.read q = s.regs.read q := by
    have eq := congrArg (fun u : State => u.regs.read q) abi.2
    simpa [Copy.ARM64.kept,Arm64.RegFile.read,a,b,c,d] using eq
  have v := congrArg State.vregs abi.2
  have f := congrArg State.fpsr abi.2
  have y := congrArg State.tpidrEl0 abi.2
  have fx : fixedRegs t = fixedRegs s :=
    Prod.ext v (Prod.ext f
      (Prod.ext y (keep 18 (by decide) (by decide) (by decide) (by decide))))
  exact ⟨abi.1.trans h.back,(congrArg State.sp abi.2).trans args.sp,
    (keep 28 (by decide) (by decide) (by decide) (by decide)).trans h.work,
    (keep 19 (by decide) (by decide) (by decide) (by decide)).trans h.idx,
    (keep 20 (by decide) (by decide) (by decide) (by decide)).trans h.limit,
    fx.trans h.fixed,run.2.2,ptr,frame,stored⟩

end Discv5.NodesSend.ARM64
