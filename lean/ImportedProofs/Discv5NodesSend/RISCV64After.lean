import ImportedProofs.Discv5NodesSend.RISCV64Call

noncomputable section

namespace Discv5.NodesSend.RISCV64
open SendMessage (Layout Input Word)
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

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

open PacketEncode.RISCV64 (fixedRegs)

variable {k : Nat} {a : Id} {rec : Record}

structure Written (p : Placement) (base : Address) (l : Layout) (r : Request) (code : Address → Prop)
    (initial : Machine) (k : Nat) (a : Id) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some (sitePC base 39)
  sp : s.regs.get? .x2 = some (level l)
  work : s.regs.get? .x26 = some l.scratch.base
  lo : s.regs.get? .x9 = some (index r k)
  hi : s.regs.get? .x18 = some r.hi
  fixed : fixedRegs s = fixedRegs initial
  ptr : s.regs.get? .x10 = some (atField l a.length)
  frame : PartialFrame l code r (ramView p (pushState p initial base 13)) (ramView p s)
  stored : Stored (ramView p s) l a
  carried : Carried s

theorem Called.record {xs} (h : Called p base l r code initial k a 35 s)
    (args : RecordArgs p l rec s)
    (entry : Discv5.Requirements.ResultRecord.RISCV64.Entry (view p s) s)
    (run : Discv5.Requirements.ResultRecord.RISCV64.Completed s t xs) :
    Here p base l r code initial k a 35 t := by
  have abi := links.record.abi (view p s) s t xs entry run
  have reg := abi.2.registers
  have ra : Discv5.Model.ResultRecord.RISCV64.link s = sitePC base 35 := Option.some.inj (args.back.symm.trans h.back)
  have carry : Held p base l r code initial k a t := by
    refine h.toHeld.transfer ?_ abi.2.memory
    intro u hu
    apply reg
    obtain ⟨pc,_,np,tmp,a0,a1,_,_⟩ := hu
    unfold Discv5.Model.ResultRecord.RISCV64.writable
    split <;> first | contradiction | rfl
  exact ⟨carry,abi.1.trans (congrArg some ra),(reg .x2 (by decide)).trans
    (args.known.trans (congrArg some args.sp))⟩

theorem Called.copy {xs} (o : Start p base l i r code initial) (h : Called p base l r code initial k a 39 s)
    (args : CopyArgs p l a rec s)
    (space : a.length + rec.bytes.length ≤ (response r).payload.length)
    (entry : Copy.RISCV64.Entry (ReqidOut.RISCV64.layout p) (childPC base .copy) s)
    (run : Copy.RISCV64.Call (childPC base .copy) s t xs) :
    Written p base l r code initial k (a ++ rec.bytes) t := by
  have abi := links.copy.abi (ReqidOut.RISCV64.layout p) (childPC base .copy) s t xs entry run
  obtain ⟨ptr,write⟩ := args.effect o.space (slice o.space space) o.distinct entry run
  have frame := h.frame.trans (write.frame o.space space)
  have stored := write.stored o.space space h.stored
  have reg := abi.1.protectedRegisters
  have ra : Copy.RISCV64.link s = sitePC base 39 := Option.some.inj (args.linkReg.symm.trans h.back)
  have carry : Carried t := by
    apply h.carried.transfer
    intro u hu
    apply reg
    obtain ⟨pc,_,np,tmp,a0,a1,a2,_⟩ := hu
    unfold Copy.RISCV64.WritableRegister
    split <;> first | contradiction | rfl
  have fx : fixedRegs t = fixedRegs s := Prod.ext (reg .x3 (by decide)) (reg .x4 (by decide))
  exact ⟨abi.2.2.trans (congrArg some ra),abi.2.1.trans (args.known.trans (congrArg some args.sp)),
    (reg .x26 (by decide)).trans h.work,(reg .x9 (by decide)).trans h.idx,
    (reg .x18 (by decide)).trans h.limit,fx.trans h.fixed,ptr,frame,stored,carry⟩

end Discv5.NodesSend.RISCV64
