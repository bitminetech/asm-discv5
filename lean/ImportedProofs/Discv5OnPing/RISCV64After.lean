import ImportedProofs.Discv5OnPing.RISCV64ToItem

noncomputable section

namespace Discv5.OnPing.RISCV64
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

open Discv5.PacketEncode.RISCV64 (fixedRegs)
variable {d : Table}

theorem Start.after_item {xs} (o : Start p base l i r code initial)
    (data : Table.Incoming (ramView p initial) l d)
    (before : Back base l initial 17 s)
    (same : CallFrame l code (ramView p (pushState p initial base 13)) (ramView p (uintCall s base (d.field l) l.scratch.base)))
    (h : ItemArgs p l d (uintCall s base (d.field l) l.scratch.base))
    (entry : ItemUInt.RISCV64.Entry (ReqidOut.RISCV64.layout p) (uintCall s base (d.field l) l.scratch.base) (childPC base .uint))
    (run : ItemUInt.RISCV64.Completed (ReqidOut.RISCV64.layout p) (childPC base .uint) (uintCall s base (d.field l) l.scratch.base) t xs) :
    Back base l initial 20 t ∧ CallFrame l code (ramView p (pushState p initial base 13)) (ramView p t) ∧
    t.regs.get? .x11 = some (Table.status (ramView p initial) l d) := by
  have abi := links.uint.abi (ReqidOut.RISCV64.layout p) (uintCall s base (d.field l) l.scratch.base) (childPC base .uint) t xs entry run
  have eq := (links.uint.memorySafety (ReqidOut.RISCV64.layout p) (uintCall s base (d.field l) l.scratch.base) (childPC base .uint) t xs entry run).2
  have valid := h.status links.uint entry run
  have scalar := data.scalar_kept o.space.inner.valid (scratch_kept o.space o.save same)
  unfold Table.status at valid
  rw [scalar] at valid
  refine ⟨?_,same.trans (memory_frame eq),valid⟩
  have keep := abi.2.2.2
  have ra : ItemUInt.RISCV64.link (uintCall s base (d.field l) l.scratch.base) = sitePC base 20 := by
    rw [ItemUInt.RISCV64.link,uint_link]; rfl
  have kept (j : Register) (ok : ItemUInt.RISCV64.WritableRegister j = false)
      (pc : j ≠ .PC) (ra : j ≠ .x1) (np : j ≠ .nextPC) (a0 : j ≠ .x10) (a1 : j ≠ .x11) :
      t.regs.get? j = s.regs.get? j :=
    (keep.protectedRegisters j ok).trans (uint_other _ _ _ _ _ pc ra np a0 a1)
  have fixed : fixedRegs t = fixedRegs s := Prod.ext
    (kept .x3 rfl (by decide) (by decide) (by decide) (by decide) (by decide))
    (kept .x4 rfl (by decide) (by decide) (by decide) (by decide) (by decide))
  refine ⟨abi.1.trans (congrArg some ra),?_,?_,fixed.trans before.fixed,?_⟩
  · exact (kept .x2 rfl (by decide) (by decide) (by decide) (by decide) (by decide)).trans before.sp
  · exact (kept .x26 rfl (by decide) (by decide) (by decide) (by decide) (by decide)).trans before.work
  · intro j hj
    by_cases zero : j = 0
    · subst j
      exact ⟨_,abi.2.2.1.trans (uint_link _ _ _ _)⟩
    obtain ⟨v,hv⟩ := before.saved j hj
    refine ⟨v,Eq.trans ?_ hv⟩
    have h : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact kept .x8 rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact kept .x9 rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact kept .x18 rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact kept .x19 rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact kept .x20 rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact kept .x21 rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact kept .x22 rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact kept .x23 rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact kept .x24 rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact kept .x25 rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact kept .x26 rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact kept .x27 rfl (by decide) (by decide) (by decide) (by decide) (by decide)

end Discv5.OnPing.RISCV64
