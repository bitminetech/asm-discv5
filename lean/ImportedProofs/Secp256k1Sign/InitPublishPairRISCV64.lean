import ImportedProofs.Secp256k1Sign.InitCommittedRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64
open Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)

set_option maxRecDepth 35000
set_option maxHeartbeats 2100000

variable {s t : CPU} {f : Frame} {e : Edge} {l : LinkLayout} {a b : Config}
    {layout : TranslatedMemory} {m n : RegisterMachine}

theorem incoming_len (view : VirtualState layout m (invoke l f e s)) :
    (m.regs.get? .x12).getD 0 = s.reg 12 := by
  have reg := view.regs.gprs 12
  change (m.regs.get? .x12).map id = _ at reg
  rw [Option.map_id,id_eq] at reg
  simp (config := {decide := true}) [reg,invoke,entryState,CPU.put,CPU.reg]

theorem At.native_stack (h : At f s (site e)) (view : VirtualState layout m (invoke l f e s)) :
    m.regs.get? .x2 = some f.sp ∧ (m.regs.get? .x1).getD 0 = f.back e := by
  have link := view.regs.gprs 1
  have sp := view.regs.gprs 2
  change (m.regs.get? .x1).map id = _ at link
  change (m.regs.get? .x2).map id = _ at sp
  rw [Option.map_id,id_eq,h.link] at link
  rw [Option.map_id,id_eq,(h.invoke_fixed (l := l)).stack] at sp
  exact ⟨sp,by rw [link];rfl⟩

theorem At.public_copy (h : At f s (site e)) (k : At f t (site e))
    (one : VirtualState layout m (invoke l f e s)) (two : VirtualState layout n (invoke l f e t))
    (dst : s.reg 10 = t.reg 10) (src : s.reg 11 = t.reg 11)
    (len : s.reg 12 = t.reg 12) :
    Copy.RISCV64.SamePublic m n := by
  obtain ⟨sp,link⟩ := h.native_stack one
  obtain ⟨tp,ret⟩ := k.native_stack two
  exact ⟨(incoming_dst one).trans (dst.trans (incoming_dst two).symm),
    (incoming_src one).trans (src.trans (incoming_src two).symm),
    congrArg BitVec.toNat ((incoming_len one).trans (len.trans (incoming_len two).symm)),
    sp.trans tp.symm,link.trans ret.symm⟩

theorem Committing.pair {p base} (h : Committing f s a) (k : Committing f t b)
    (one : VirtualState layout m (invoke l f .publish s)) (two : VirtualState layout n (invoke l f .publish t))
    (left : Copy.RISCV64.Entry p base m)
    (right : Copy.RISCV64.Entry p base n) :
    ∃ u v tr, Copied 2096 p base m u tr ∧
      Copied 2096 p base n v tr := by
  apply copy_pair left right (h.sitePC.public_copy k.sitePC one two (h.dst.trans k.dst.symm)
    (h.src.trans k.src.symm) (h.len.trans k.len.symm))
  · exact congrArg BitVec.toNat ((incoming_len one).trans h.len)
  · exact congrArg BitVec.toNat ((incoming_len two).trans k.len)

theorem At.public_zero (h : At f s (site e)) (k : At f t (site e))
    (one : VirtualState layout m (invoke l f e s)) (two : VirtualState layout n (invoke l f e t))
    (dst : s.reg 10 = t.reg 10)
    (len : s.reg 11 = t.reg 11) :
    Zero.RISCV64.PublicEq m n := by
  obtain ⟨sp,link⟩ := h.native_stack one
  obtain ⟨tp,ret⟩ := k.native_stack two
  exact ⟨(incoming_dst one).trans (dst.trans (incoming_dst two).symm),
    (incoming_src one).trans (len.trans (incoming_src two).symm),
    link.trans ret.symm,sp.trans tp.symm⟩

theorem Clearing.pair {p ram base} (h : Clearing f s a) (k : Clearing f t b)
    (one : VirtualState layout m (invoke l f .clear s)) (two : VirtualState layout n (invoke l f .clear t))
    (left : Zero.RISCV64.Entry p ram base m)
    (right : Zero.RISCV64.Entry p ram base n) :
    ∃ u v tr, Zeroed 243296 p base m u tr ∧
      Zeroed 243296 p base n v tr := by
  apply zero_pair left right (h.sitePC.public_zero k.sitePC one two (h.dst.trans k.dst.symm)
    (h.len.trans k.len.symm))
  · exact congrArg BitVec.toNat ((incoming_src one).trans h.len)
  · exact congrArg BitVec.toNat ((incoming_src two).trans k.len)

end Discv5.Init.RISCV64
