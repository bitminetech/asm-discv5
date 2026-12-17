import ImportedProofs.Discv5NodesSend.RISCV64Writer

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

theorem Prepared.scalar {j : SiteIndex} {a : Id} {v : Word} {xs}
    (o : Start p base l i r code initial) (ready : Prepared p base l r code initial j a s)
    (args : ScalarArgs l a v s)
    (bound : a.length + (RLPUInt.reference v).length ≤ (response r).payload.length)
    (entry : RLPUInt.RISCV64.Entry (scalarLayout p) s (childPC base .scalar))
    (run : RLPUInt.RISCV64.Completed (scalarLayout p) (childPC base .scalar) s t xs) :
    Writing p base l r code initial j (a ++ (RLPUInt.reference v)) t := by
  have abi := links.scalar.abi (scalarLayout p) s (childPC base .scalar) t xs entry run
  have keep := abi.2.2.2
  obtain ⟨ptr,put⟩ := scalar_effect links.scalar args (slice o.space bound) o.space o.distinct entry run
  have frame := ready.frame.trans (put.frame o.space bound)
  have stored := put.stored o.space bound ready.stored
  have ra : RLPUInt.RISCV64.link s = sitePC base j := Option.some.inj (args.linkReg.symm.trans ready.back)
  have reg := keep.protectedRegisters
  refine ⟨abi.1.trans (congrArg some ra),abi.2.1.trans (args.known.trans (congrArg some args.sp)),
    (reg .x26 (by decide)).trans ready.work,(reg .x9 (by decide)).trans ready.lo,
    (reg .x18 (by decide)).trans ready.hi,
    (reg .x19 (by decide)).trans ready.total,
    (reg .x20 (by decide)).trans ready.size,
    ?_,ptr,frame,stored,?_⟩
  exact (show fixedRegs t = fixedRegs s from
    Prod.ext (reg .x3 (by decide)) (reg .x4 (by decide))).trans ready.fixed
  intro j hj nz
  obtain ⟨v,hv⟩ := ready.carried j hj nz
  refine ⟨v,Eq.trans ?_ hv⟩
  have split : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := by omega
  rcases split with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact reg .x8 (by decide)
  · exact reg .x9 (by decide)
  · exact reg .x18 (by decide)
  · exact reg .x19 (by decide)
  · exact reg .x20 (by decide)
  · exact reg .x21 (by decide)
  · exact reg .x22 (by decide)
  · exact reg .x23 (by decide)
  · exact reg .x24 (by decide)
  · exact reg .x25 (by decide)
  · exact reg .x26 (by decide)
  · exact reg .x27 (by decide)

theorem Prepared.header {j : SiteIndex} {a : Id} {v : Word} {xs}
    (o : Start p base l i r code initial) (ready : Prepared p base l r code initial j a s)
    (args : HeaderArgs l a v s)
    (bound : a.length + (RLPHeader.reference v 192#64).length ≤ (response r).payload.length)
    (entry : RLPHeader.RISCV64.Entry (scalarLayout p) s (childPC base .header))
    (run : RLPHeader.RISCV64.Completed (scalarLayout p) (childPC base .header) s t xs) :
    Writing p base l r code initial j (a ++ (RLPHeader.reference v 192#64)) t := by
  have abi := links.header.abi (scalarLayout p) s (childPC base .header) t xs entry run
  have keep := abi.2.2.2
  obtain ⟨ptr,put⟩ := header_effect links.header args (slice o.space bound) o.space o.distinct entry run
  have frame := ready.frame.trans (put.frame o.space bound)
  have stored := put.stored o.space bound ready.stored
  have ra : RLPHeader.RISCV64.link s = sitePC base j := Option.some.inj (args.linkReg.symm.trans ready.back)
  have reg := keep.protectedRegisters
  refine ⟨abi.1.trans (congrArg some ra),abi.2.1.trans (args.known.trans (congrArg some args.sp)),
    (reg .x26 (by decide)).trans ready.work,(reg .x9 (by decide)).trans ready.lo,
    (reg .x18 (by decide)).trans ready.hi,
    (reg .x19 (by decide)).trans ready.total,
    (reg .x20 (by decide)).trans ready.size,
    ?_,ptr,frame,stored,?_⟩
  exact (show fixedRegs t = fixedRegs s from
    Prod.ext (reg .x3 (by decide)) (reg .x4 (by decide))).trans ready.fixed
  intro j hj nz
  obtain ⟨v,hv⟩ := ready.carried j hj nz
  refine ⟨v,Eq.trans ?_ hv⟩
  have split : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := by omega
  rcases split with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact reg .x8 (by decide)
  · exact reg .x9 (by decide)
  · exact reg .x18 (by decide)
  · exact reg .x19 (by decide)
  · exact reg .x20 (by decide)
  · exact reg .x21 (by decide)
  · exact reg .x22 (by decide)
  · exact reg .x23 (by decide)
  · exact reg .x24 (by decide)
  · exact reg .x25 (by decide)
  · exact reg .x26 (by decide)
  · exact reg .x27 (by decide)

theorem Writing.scalar (o : Start p base l i r code initial) (w : Writing p base l r code initial 20 r.idBytes s)
    (m : ScalarMapping p (scalarCall s base r.total) (childPC base .scalar) code)
    (g0 : ∀ u, Kept s u → u.mem = s.mem → Ready p u base (link initial)) :
    BodyReplay base (link initial) s (scalarEvents base) (scalarCall s base r.total) ∧
    Prepared p base l r code initial 22 r.idBytes (scalarCall s base r.total) ∧
    ScalarArgs l r.idBytes r.total (scalarCall s base r.total) ∧
    RLPUInt.RISCV64.Entry (scalarLayout p) (scalarCall s base r.total) (childPC base .scalar) := by
  have path := scalar_call g0 w.pc w.total (o.aligned .scalar)
  have x1 : (scalarCall s base r.total).regs.get? .x1 = some (sitePC base 22) := by
    unfold scalarCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put]
  have x2 : (scalarCall s base r.total).regs.get? .x2 = some (level l) := by
    unfold scalarCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact w.sp
  have x3 : (scalarCall s base r.total).regs.get? .x3 = s.regs.get? .x3 := by
    unfold scalarCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
  have x4 : (scalarCall s base r.total).regs.get? .x4 = s.regs.get? .x4 := by
    unfold scalarCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
  have x26 : (scalarCall s base r.total).regs.get? .x26 = some l.scratch.base := by
    unfold scalarCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact w.work
  have x9 : (scalarCall s base r.total).regs.get? .x9 = some r.lo := by
    unfold scalarCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact w.lo
  have x18 : (scalarCall s base r.total).regs.get? .x18 = some r.hi := by
    unfold scalarCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact w.hi
  have x19 : (scalarCall s base r.total).regs.get? .x19 = some r.total := by
    unfold scalarCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact w.total
  have x20 : (scalarCall s base r.total).regs.get? .x20 = some r.size := by
    unfold scalarCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact w.size
  have x10 : (scalarCall s base r.total).regs.get? .x10 = some (atField l r.idBytes.length) := by
    unfold scalarCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact w.ptr
  have x11 : (scalarCall s base r.total).regs.get? .x11 = some r.total := by
    unfold scalarCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put]
  have arg : ScalarArgs l r.idBytes r.total (scalarCall s base r.total) := by
    refine ⟨⟨o.arch,?_,?_⟩,?_,?_,?_,?_,?_⟩
    · unfold stackPointer; rw [x2]; rfl
    · unfold stackPointer; rw [x2]; rfl
    · rw [RLPUInt.RISCV64.pointer,x10]; rfl
    · rw [RLPUInt.RISCV64.inputValue,x11]; rfl
    · rw [RLPUInt.RISCV64.pointer,x10]; rfl
    · rw [RLPUInt.RISCV64.inputValue,x11]; rfl
    · rw [RLPUInt.RISCV64.link,x1]; rfl
  have fixed : fixedRegs (scalarCall s base r.total) = fixedRegs s := Prod.ext x3 x4
  have saved : Carried (scalarCall s base r.total) := by
    apply w.carried.transfer
    intro u hu
    obtain ⟨pc,ra,np,_,_,a1,a2,_⟩ := hu
    unfold scalarCall called
    rw [read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ np,
      advance_other _ _ _ _ _ pc a1 np]
  exact ⟨path.1,⟨x1,x26,x9,x18,x19,x20,fixed.trans w.fixed,w.frame,w.stored,saved⟩,arg,
    scalar_entry o.space arg (slice o.space (space_total r)) m (read_put _ _ _)⟩

theorem Writing.header (o : Start p base l i r code initial) (w : Writing p base l r code initial 22 (mid r) s)
    (m : HeaderMapping p (headerCall s base r.size) (childPC base .header) code)
    (g0 : ∀ u, Kept s u → u.mem = s.mem → Ready p u base (link initial)) :
    BodyReplay base (link initial) s (headerEvents base) (headerCall s base r.size) ∧
    Prepared p base l r code initial 25 (mid r) (headerCall s base r.size) ∧
    HeaderArgs l (mid r) r.size (headerCall s base r.size) ∧
    RLPHeader.RISCV64.Entry (scalarLayout p) (headerCall s base r.size) (childPC base .header) := by
  have path := header_call g0 w.pc w.size (o.aligned .header)
  have x1 : (headerCall s base r.size).regs.get? .x1 = some (sitePC base 25) := by
    unfold headerCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put]
  have x2 : (headerCall s base r.size).regs.get? .x2 = some (level l) := by
    unfold headerCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact w.sp
  have x3 : (headerCall s base r.size).regs.get? .x3 = s.regs.get? .x3 := by
    unfold headerCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
  have x4 : (headerCall s base r.size).regs.get? .x4 = s.regs.get? .x4 := by
    unfold headerCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
  have x26 : (headerCall s base r.size).regs.get? .x26 = some l.scratch.base := by
    unfold headerCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact w.work
  have x9 : (headerCall s base r.size).regs.get? .x9 = some r.lo := by
    unfold headerCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact w.lo
  have x18 : (headerCall s base r.size).regs.get? .x18 = some r.hi := by
    unfold headerCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact w.hi
  have x19 : (headerCall s base r.size).regs.get? .x19 = some r.total := by
    unfold headerCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact w.total
  have x20 : (headerCall s base r.size).regs.get? .x20 = some r.size := by
    unfold headerCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact w.size
  have x10 : (headerCall s base r.size).regs.get? .x10 = some (atField l (mid r).length) := by
    unfold headerCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact w.ptr
  have x11 : (headerCall s base r.size).regs.get? .x11 = some r.size := by
    unfold headerCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put]
  have x12 : (headerCall s base r.size).regs.get? .x12 = some 192#64 := by
    unfold headerCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put]
    rfl
  have arg : HeaderArgs l (mid r) r.size (headerCall s base r.size) := by
    refine ⟨⟨o.arch,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩
    · unfold stackPointer; rw [x2]; rfl
    · unfold stackPointer; rw [x2]; rfl
    · rw [RLPHeader.RISCV64.pointer,x10]; rfl
    · rw [RLPHeader.RISCV64.inputValue,x11]; rfl
    · rw [RLPHeader.RISCV64.tag,x12]; rfl
    · rw [RLPHeader.RISCV64.tag,x12]; rfl
    · rw [RLPHeader.RISCV64.pointer,x10]; rfl
    · rw [RLPHeader.RISCV64.inputValue,x11]; rfl
    · rw [RLPHeader.RISCV64.link,x1]; rfl
  have fixed : fixedRegs (headerCall s base r.size) = fixedRegs s := Prod.ext x3 x4
  have saved : Carried (headerCall s base r.size) := by
    apply w.carried.transfer
    intro u hu
    obtain ⟨pc,ra,np,_,_,a1,a2,_⟩ := hu
    unfold headerCall called
    rw [read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ np,
      advance_other _ _ _ _ _ pc a2 np,advance_other _ _ _ _ _ pc a1 np]
  exact ⟨path.1,⟨x1,x26,x9,x18,x19,x20,fixed.trans w.fixed,w.frame,w.stored,saved⟩,arg,
    header_entry o.space arg (slice o.space (space_header r)) m (read_put _ _ _)⟩

end Discv5.NodesSend.RISCV64
