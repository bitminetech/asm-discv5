import Proofs.Discv5SessionPutRISCV64PatchSail
import Proofs.Discv5SessionPutRISCV64PatchSegment
import Proofs.Discv5SessionPutRISCV64Memory
import Proofs.Discv5SessionPutRISCV64Loans
import Proofs.Discv5BucketRISCV64Spills

namespace Discv5.SessionPut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site link)
open Discv5.StoreBE.RISCV64 (patchRAM)
open Discv5.SessionFind.RISCV64 (volatile executeScalar)
open Discv5.Bucket.RISCV64 (Placement add_immediate patchWord word_regs)

abbrev Index := Fin 71

theorem sites_length : sites.length = 71 := rfl

def siteAt (i : Index) : Site := sites[i.val]'(by simpa only [sites_length] using i.isLt)

theorem site_mem (i : Index) : siteAt i ∈ sites := List.getElem_mem _

def sitePC (base : Address) (i : Index) : Address := base + BitVec.ofNat 64 (siteAt i).offset

def fall (base : Address) (i : Index) : Address :=
  sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width

def prepared (base : Address) (i : Index) (s : Machine) : Machine := put s .nextPC (fall base i)

structure Cursor (p : Placement) (initial : Machine) (base : Address) (i : Index) (s : Machine) : Prop where
  frame : ObserveFrame p initial s
  pc : s.regs.get? .PC = some (sitePC base i)

theorem Cursor.preparedFrame {p : Placement} {initial s : Machine} {base : Address} {i : Index}
    (c : Cursor p initial base i s) : ObserveFrame p initial (prepared base i s) :=
  c.frame.put .nextPC _ (by decide)

theorem Cursor.advance {p : Placement} {initial s u : Machine} {base : Address} {i j : Index}
    (entry : Entry p initial base) (c : Cursor p initial base i s)
    (step : (executeScalar (siteAt i).scalar).run (prepared base i s) = .ok (.Retire_Success ()) u)
    (next : u.regs.get? .nextPC = some (sitePC base j))
    (frame : ObserveFrame p initial u) :
    Replay base (link initial) s [observed s (sitePC base i) (siteAt i)] (put u .PC (sitePC base j)) ∧
      Cursor p initial base j (put u .PC (sitePC base j)) :=
  ⟨retire_at entry c.frame (site_mem i) c.pc step next, frame.put .PC _ (by decide), read_put _ _ _⟩

theorem Cursor.advancePatch {p : Placement} {initial s u : Machine} {base : Address} {i j : Index}
    (entry : Entry p initial base) (c : Cursor p initial base i s)
    (step : (executeScalar (siteAt i).scalar).run (prepared base i s) = .ok (.Retire_Success ()) u)
    (commutes : ∀ phys value, Peer p initial base phys →
      (executeScalar (siteAt i).scalar).run (patchRAM (prepared base i s) phys value) =
        .ok (.Retire_Success ()) (patchRAM u phys value))
    (next : u.regs.get? .nextPC = some (sitePC base j))
    (frame : ObserveFrame p initial u) :
    PatchSegment p initial base s [observed s (sitePC base i) (siteAt i)] (put u .PC (sitePC base j)) ∧
      Cursor p initial base j (put u .PC (sitePC base j)) := by
  obtain ⟨original, newCursor⟩ := c.advance entry step next frame
  exact ⟨.one original (fun phys value peer =>
    patch_parent_retirement entry c.frame peer value (site_mem i) c.pc (commutes phys value peer) next), newCursor⟩

def allocation (s : Machine) (base : Address) : Machine :=
  put (put (prepared base 0 s) .x2 (localStack s).base) .PC (sitePC base 1)

theorem allocate_stack {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    PatchSegment p s base s [observed s (sitePC base 0) (siteAt 0)] (allocation s base) ∧
      Cursor p s base 1 (allocation s base) := by
  let next := prepared base 0 s
  have start : sitePC base 0 = base := by
    change base + 0#64 = base
    exact BitVec.add_zero _
  have c : Cursor p s base 0 s := ⟨.refl _ _, start.symm ▸ entry.pc⟩
  have sr : next.regs.get? .x2 = some (stackPointer s) :=
    (read_put_other _ _ _ _ (by decide)).trans entry.stackReg
  have readSP : (rX_bits (.Regidx 2#5)).run next = .ok (stackPointer s) next := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read next .x2 (stackPointer s) sr]
  have effect : (executeScalar (siteAt 0).scalar).run next =
      .ok (.Retire_Success ()) (put next .x2 (localStack s).base) := by
    change (executeScalar (.ITYPE (-112, .Regidx 2, .Regidx 2, .ADDI))).run next = _
    apply add_immediate _ _ _ _ readSP
    change (wX_bits (.Regidx 2) (stackPointer s + (-112#64))).run next = _
    rw [← BitVec.sub_eq_add_neg]
    rfl
  have nextPC : (put next .x2 (localStack s).base).regs.get? .nextPC = some (sitePC base 1) := by
    rw [read_put_other _ _ _ _ (by decide)]
    unfold next prepared
    rw [read_put]
    change some (base + 0#64 + 2#64) = some (base + 2#64)
    rw [BitVec.add_zero]
  exact c.advancePatch entry effect (fun phys value _ =>
    patch_execution (commuting_immediate (-112) (.Regidx 2) (.Regidx 2) .ADDI) effect phys value)
    nextPC (c.preparedFrame.put .x2 _ (by decide))

end Discv5.SessionPut.RISCV64
