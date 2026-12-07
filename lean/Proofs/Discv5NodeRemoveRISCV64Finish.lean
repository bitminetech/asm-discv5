import Proofs.Discv5NodeRemoveRISCV64Call

namespace Discv5.Model.NodeRemove.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.Reference.NodeCount (slotAddress slots slotSize resultAddress)
open Discv5.Reference.NodeRemove (scan scan_index promoted promoteStores stores)
open Discv5.Model.NodeRemove.ARM64 (slotInside)

set_option maxRecDepth 20000

theorem finish_return {place : Placement} {s t : Machine} {i : Nat} (entry : CallEntry place s i)
    (start : Cursor place (tableRegion place s) s (pc s) 31 t) :
    ∃ final, FramedReplay place (tableRegion place s) (pc s) t (noAccess (pc s) [31]) final ∧
      final.regs.get? .PC = some (link s) ∧ final.mem = t.mem ∧
      Stable place (tableRegion place s) s final := by
  let ready := prepared (pc s) 31 t
  have stable := stable_after_prepared (base := pc s) (site := 31) start.frame
  obtain ⟨compressed, noLandingPad⟩ := entry.env.platform.profile ready stable
  have atLink := (stable.1.registers .x1 rfl).trans entry.linkReg
  have atNext := read_put t .nextPC (sequentialTarget (pc s) 31)
  have executed := run_return ready (link s) _ atLink atNext entry.linkAligned compressed noLandingPad
  have result := start.retired entry.env (link s) executed
  exact ⟨_, result.1, result.2, rfl, stable_unchanged start.frame result.1.kept rfl⟩

set_option maxHeartbeats 3500000 in
set_option linter.unusedSimpArgs false in
theorem promote_finish {place : Placement} {s t : Machine} {i j : Nat} (entry : CallEntry place s i)
    (start : Cursor place (tableRegion place s) s (pc s) 25 t)
    (inside : j < slots)
    (selected : t.regs.get? .x29 = some (slotAddress (tableBase (place.mapping s) s) j)) :
    let address := slotAddress (tableBase (place.mapping s) s) j
    ∃ final, FramedReplay place (tableRegion place s) (pc s) t (finishTrace (pc s) (scratch s) (some address)).tail final ∧
      final.regs.get? .PC = some (link s) ∧
      final.mem = ((promoteStores address (currentTime place s)).foldl (applyStore place) t).mem ∧
      Stable place (tableRegion place s) s final := by
  let base := pc s
  let addr := slotAddress (tableBase (place.mapping s) s) j
  have grant (off : Nat) (insideOff : off < slotSize) :
      (tableRegion place s).Contains (addr + BitVec.ofNat 64 off) :=
    slotInside entry.tableValid inside insideOff
  have p25 := write25 entry.env start
  let u := writeAdvanced base 25 t .x30 1#64
  have su : Cursor place (tableRegion place s) s base 26 u := p25.2
  have u29 : u.regs.get? .x29 = some addr := by
    simp [u, written_read_other]
    exact selected
  have u30 : u.regs.get? .x30 = some (1#64) := written_read_next _ _ _ _ _ (by decide)
  have p26 := store26 entry.env su addr u29 1 u30 (grant 104 (by decide))
  let v := storedByte place base 26 u (addr + 104#64) 1
  have sv : Cursor place (tableRegion place s) s base 27 v := p26.2
  have v29 : v.regs.get? .x29 = some addr :=
    (storedByte_read _ _ _ _ _ (by decide) (by decide)).trans u29
  have p27 := store27 entry.env sv addr v29 (grant 106 (by decide))
  let w := storedByte place base 27 v (addr + 106#64) 0
  have sw : Cursor place (tableRegion place s) s base 28 w := p27.2
  have w29 : w.regs.get? .x29 = some addr :=
    (storedByte_read _ _ _ _ _ (by decide) (by decide)).trans v29
  have p28 := store28 entry.env sw addr w29 (grant 107 (by decide))
  let x := storedByte place base 28 w (addr + 107#64) 0
  have sx : Cursor place (tableRegion place s) s base 29 x := p28.2
  have x10 := (sx.frame.1.registers .x10 rfl).trans entry.contextReg
  have p29 := write29 entry.env sx (scratch s) x10
    (.inl (contextSpan entry (off := 24) (by decide))) (add_aligned _ 24 entry.contextAligned (by decide))
  have time := mappedContext entry sx.frame (off := 24) (by decide)
  change mappedBytes (place.mapping x) (scratch s + 24#64) 8 = currentTime place s at time
  simp only [time] at p29
  let y := writeAdvanced base 29 x .x30 (currentTime place s)
  have sy : Cursor place (tableRegion place s) s base 30 y := p29.2
  have y29 : y.regs.get? .x29 = some addr := by
    simp [y, x, storedByte_read, written_read_other]
    exact w29
  have y30 : y.regs.get? .x30 = some (currentTime place s) := written_read_next _ _ _ _ _ (by decide)
  have aligned : (addr + 128#64).toNat % 8 = 0 :=
    add_aligned _ 128 (slot_aligned _ j entry.tableAligned) (by decide)
  have p30 := store30 entry.env sy addr y29 _ y30 aligned (tableSpan entry inside (off := 128) (by decide))
  let z := storedWord place base 30 y (addr + 128#64) (currentTime place s)
  have sz : Cursor place (tableRegion place s) s base 31 z := p30.2
  obtain ⟨final, returned, linkOK, sameMem, stable⟩ := finish_return entry sz
  refine ⟨final, ?_, linkOK, sameMem, stable⟩
  simpa [finishTrace, noAccess] using
    p25.1.trans (p26.1.trans (p27.1.trans (p28.1.trans (p29.1.trans (p30.1.trans returned)))))

end Discv5.Model.NodeRemove.RISCV64
