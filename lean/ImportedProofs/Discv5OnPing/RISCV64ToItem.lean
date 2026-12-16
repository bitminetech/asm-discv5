import ImportedProofs.Discv5OnPing.RISCV64Back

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

theorem memory_frame (eq : t.mem = s.mem) : CallFrame l code (ramView p s) (ramView p t) := by
  intro q _ _
  change (t.mem[(p.physical q).toNat]?).getD 0 = (s.mem[(p.physical q).toNat]?).getD 0
  rw [eq]

theorem uint_other (t : Machine) (base field work : Address) (j : Register)
    (pc : j ≠ .PC) (ra : j ≠ .x1) (np : j ≠ .nextPC) (a0 : j ≠ .x10) (a1 : j ≠ .x11) :
    (uintCall t base field work).regs.get? j = t.regs.get? j := by
  unfold uintCall called
  rw [read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ np,
    advance_other _ _ _ _ _ pc a0 np,advance_other _ _ _ _ _ pc a1 np]

theorem uint_link (t : Machine) (base field work : Address) :
    (uintCall t base field work).regs.get? .x1 = some (sitePC base 20) := by
  unfold uintCall called
  rw [read_put_other _ _ _ _ (by decide),read_put]

namespace Start
variable (o : Start p base l i r code initial)
include o

omit o in
theorem uint_frame (eq : t.mem = (first p base initial l).mem) :
    CallFrame l code (ramView p (pushState p initial base 13)) (ramView p (uintCall t base (d.field l) l.scratch.base)) := by
  have same : CallFrame l code (ramView p (pushState p initial base 13)) (ramView p t) :=
    CallFrame.trans called_frame (memory_frame eq)
  exact same

theorem uint_args (data : Table.Incoming (ramView p initial) l d)
    (h : Back base l initial 17 t) (eq : t.mem = (first p base initial l).mem) :
    ItemArgs p l d (uintCall t base (d.field l) l.scratch.base) := by
  have incoming := data.keep o.space.inner.valid (scratch_kept o.space o.save (uint_frame eq (d := d)))
  have top : (uintCall t base (d.field l) l.scratch.base).regs.get? .x2 = some (level l) :=
    (uint_other _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.sp
  have work : (uintCall t base (d.field l) l.scratch.base).regs.get? .x10 = some l.scratch.base := by
    unfold uintCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put]
  have field : (uintCall t base (d.field l) l.scratch.base).regs.get? .x11 = some (d.field l) := by
    unfold uintCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put]
  refine ⟨⟨o.arch,?_,?_⟩,?_,?_,incoming,?_,?_,?_⟩
  · unfold stackPointer; rw [top]; rfl
  · unfold stackPointer; rw [top]; rfl
  · rw [ItemUInt.RISCV64.scratch,work]; rfl
  · rw [ItemUInt.RISCV64.item,field]; rfl
  · rw [ItemUInt.RISCV64.scratch,work]; rfl
  · rw [ItemUInt.RISCV64.item,field]; rfl
  · rw [ItemUInt.RISCV64.link,uint_link]; rfl

end Start
end Discv5.OnPing.RISCV64
