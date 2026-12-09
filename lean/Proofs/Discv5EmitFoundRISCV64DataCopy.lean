import Proofs.Discv5EmitFoundRISCV64IdCopy

namespace Discv5.EmitFound.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.MsgFinish.RISCV64 (Gpr)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def dataTrace (s : Machine) (base : Address) : List Discv5.Bucket.RISCV64.Access :=
  [event base 32, event base 33 (offsetField s), event base 34, event base 35, event base 36]

private theorem entered_cells_data {p : Placement} {s v : Machine} {pc ra : Address}
    (cells : stackCells p s v) : stackCells p s (entered v pc ra) := cells

theorem prepare_data_copy {p : Placement} {s child t : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (fits : Fits p s)
    (regs : CopyRegisters p s child) (saved : stackCells p s child)
    (copied : CopyResult p s child t (targetRegion s) (destinationId p s) (idResume base)) :
    ∃ u, BodyReplay base (link s) t (dataTrace s base) u ∧
      CopyReady p s u base (recordLoan p s) (destinationData p s) (copyResume base) ∧
      stackCells p s u ∧ u.mem = t.mem := by
  have cursor : LiveCursor p s base 32 t :=
    ⟨copied.frame, copied.pc, copied.sp, copied.stack entry fits (id_loans entry fits) saved⟩
  have cache := (copied.kept.protectedRegisters .x9 rfl).trans regs.cache
  have savedSize := (copied.kept.protectedRegisters .x18 rfl).trans regs.size
  have reserve := (copied.kept.protectedRegisters .x19 rfl).trans regs.reserve
  have ready : Gpr.read (prepared base 32 t) .x19 = some (outputRegion p s).base :=
    (read_put_other _ _ _ _ (by decide)).trans reserve
  let a := writeAdvance base 32 t .x10 ((outputRegion p s).base + (56 : BitVec 12).signExtend 64) (sitePC base 33)
  obtain ⟨ptr, c33⟩ := cursor.addAt (j := 33) entry .x10 .x19 _ 56 ready rfl rfl
  have x9 : a.regs.get? .x9 = some (byteList s) := by
    simp (config := {decide := true}) only [a, prepared, writeAdvance, Gpr.write, read_put_other, cache]
  let b := writeAdvance base 33 a .x5 (cachedOffset p s) (sitePC base 34)
  obtain ⟨read, frame⟩ := load_cache_at (j := 34) entry c33.frame c33.pc .x5 8 x9
    rfl rfl (offset_span entry) (cache_aligned entry).1
  have c34 : LiveCursor p s base 34 b := by
    refine ⟨frame, read_put _ _ _, ?_, c33.memory⟩
    unfold b writeAdvance prepared Gpr.write
    rw [read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide),
      read_put_other _ _ _ _ (by decide)]
    exact c33.stack
  have sourceReg : Gpr.read (prepared base 34 b) .x9 = some (byteList s) := by
    simp (config := {decide := true}) only [b, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, x9]
  have offset : Gpr.read (prepared base 34 b) .x5 = some (cachedOffset p s) := by
    simp (config := {decide := true}) only [b, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]
  let c := writeAdvance base 34 b .x11 ((recordLoan p s).base) (sitePC base 35)
  obtain ⟨start, c35⟩ := c34.sumAt (j := 35) entry .x11 .x9 .x5 _ _ sourceReg offset rfl rfl
  have lentSize : Gpr.read (prepared base 35 c) .x18 = some (cacheLengthWord p s) := by
    simp (config := {decide := true}) only [c, b, a, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, savedSize]
  let d := writeAdvance base 35 c .x12 (0#64 + cacheLengthWord p s) (sitePC base 36)
  obtain ⟨size, c36⟩ := c35.sumAt (j := 36) entry .x12 .zero .x18 0 _ rfl lentSize rfl rfl
  obtain ⟨jal, frameAfter, pc, ra⟩ := copy_jump entry c36.frame c36.pc
  let u := entered d (copyPC base) (copyResume base)
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · simpa only [dataTrace, List.append_assoc, List.singleton_append] using
      ((((ptr.append read).append start).append size).append jal)
  · refine ⟨frameAfter, pc, ?_, ra, ?_, ?_, ?_⟩
    · unfold u entered
      rw [read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide),
        read_put_other _ _ _ _ (by decide)]
      exact c36.stack
    · simp (config := {decide := true}) only [u, d, c, b, a, entered, prepared, writeAdvance, Gpr.write, read_put_other, read_put]
      rfl
    · simp (config := {decide := true}) only [u, d, c, entered, prepared, writeAdvance, Gpr.write, read_put_other, read_put]
    · simp (config := {decide := true}) only [u, d, entered, prepared, writeAdvance, Gpr.write, read_put_other, read_put, BitVec.zero_add]
      change some (cacheLengthWord p s) = some (BitVec.ofNat 64 (cacheLengthWord p s).toNat)
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · change stackCells p s (entered d (copyPC base) (copyResume base))
    exact entered_cells_data c36.memory
  · rfl

end Discv5.EmitFound.RISCV64
