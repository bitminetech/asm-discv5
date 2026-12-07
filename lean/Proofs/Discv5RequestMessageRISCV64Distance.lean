import Proofs.Discv5RequestMessageRISCV64FindnodeStart

namespace Discv5.RequestMessage.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

theorem distance_list_length (p : Placement) (s : Machine) :
    (distances p s).length = distanceCount p s := by simp [distances]

private theorem take_next {α : Type} (values : List α) (n : Nat) (inside : n < values.length) :
    values.take (n + 1) = values.take n ++ [values[n]] := by
  induction n generalizing values with
  | zero => cases values <;> first | contradiction | rfl
  | succ n ih =>
    cases values with
    | nil => contradiction
    | cons head tail =>
      simp only [List.take_succ_cons, List.cons_append]
      exact congrArg (List.cons head) (ih tail (by simpa using inside))

theorem distance_prepend_bound (p : Placement) (s : Machine) (n : Nat) :
    (distanceBodySoFar p s n).length ≤ 9 * n := by
  have bound := distance_payload_bound ((distances p s).take n)
  have cut : ((distances p s).take n).length ≤ n := by rw [List.length_take]; exact Nat.min_le_left _ _
  unfold distanceBodySoFar
  omega

theorem distance_add_one (p : Placement) (s : Machine) (n : Nat) (inside : n < distanceCount p s) :
    distanceBodySoFar p s (n + 1) =
      distanceBodySoFar p s n ++ RLPUInt.ethlibReference ((distanceWord p s n).zeroExtend 64) := by
  unfold distanceBodySoFar distanceBody
  rw [take_next _ _ (by rw [distance_list_length]; exact inside), List.flatMap_append]
  simp [distances]

private theorem shiftIndex {p : Placement} {initial s : Machine} {base : Address} {n : Nat}
    (entry : Entry p initial base) (scan : ScanCursor p initial base 41 s n) (small : n < 3) :
    let t := writeAdvance base 41 s .x5 (BitVec.ofNat 64 (2 * n)) (sitePC base 42)
    CallerReplay base (link initial) s [event base 41] t ∧ Cursor p initial base 42 t := by
  have ready : Gpr.read (prepared base 41 s) .x20 = some (BitVec.ofNat 64 n) :=
    (read_put_other _ _ _ _ (by decide)).trans scan.index
  have execute : (executeScalar (siteAt 41).scalar).run (prepared base 41 s) =
      .ok (.Retire_Success ()) (Gpr.write (prepared base 41 s) .x5 (BitVec.ofNat 64 (2 * n))) := by
    change (execute_SHIFTIOP 1 (.Regidx 20) (.Regidx 5) .SLLI).run _ = _
    have read : (rX_bits (.Regidx 20)).run (prepared base 41 s) =
        .ok (BitVec.ofNat 64 n) (prepared base 41 s) := Gpr.run_read _ .x20 _ ready
    simp only [execute_SHIFTIOP, run_bind, run_pure, read, RETIRE_SUCCESS]
    have indices : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases indices with rfl | rfl | rfl <;> rfl
  exact scan.cursor.writeAt entry .x5 _ 0 execute rfl rfl

def distanceArgsTrace (s : Machine) (base : Address) (n : Nat) : List Access :=
  [event base 41, event base 42, event base 43 (distanceAddress s n), event base 44]

theorem distance_arguments {p : Placement} {initial s : Machine} {base : Address} {n : Nat}
    (entry : Entry p initial base) (scan : ScanCursor p initial base 41 s n) (small : n < 3) :
    ∃ t, CallerReplay base (link initial) s (distanceArgsTrace initial base n) t ∧
      ScanCursor p initial base 45 t n ∧
      t.regs.get? .x10 = some (nextDistance p initial n) ∧
      t.regs.get? .x11 = some ((distanceWord p initial n).zeroExtend 64) ∧ t.mem = s.mem := by
  let u := writeAdvance base 41 s .x5 (BitVec.ofNat 64 (2 * n)) (sitePC base 42)
  obtain ⟨r41, c41⟩ := shiftIndex entry scan small
  have requestRead : Gpr.read (prepared base 42 u) .x9 = some (request initial) := by
    simp (config := {decide := true}) only [u, prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, scan.requestReg]
  have indexRead : Gpr.read (prepared base 42 u) .x5 = some (BitVec.ofNat 64 (2 * n)) := by
    simp (config := {decide := true}) only [u, prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put]
  let addr := BitVec.ofNat 64 (2 * n) + request initial
  let v := writeAdvance base 42 u .x5 addr (sitePC base 43)
  obtain ⟨r42, c42⟩ := c41.sumAt (j := 43) entry .x5 .x5 .x9 _ _ indexRead requestRead rfl rfl
  have addressReg : v.regs.get? .x5 = some addr := by
    simp (config := {decide := true}) only [v, prepared, Gpr.write, writeAdvance, read_put_other, read_put]
  have addressRead : Gpr.read (prepared base 43 v) .x5 = some addr :=
    (read_put_other _ _ _ _ (by decide)).trans addressReg
  have imm : addr + (140 : BitVec 12).signExtend 64 = distanceAddress initial n := by
    change (BitVec.ofNat 64 (2 * n) + request initial) + BitVec.ofNat 64 140 =
      request initial + BitVec.ofNat 64 (140 + 2 * n)
    rw [BitVec.add_comm (BitVec.ofNat 64 (2 * n)) (request initial), BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm (2 * n)]
  have span := request_span entry (offset := 140 + 2 * n) (width := 2) (by omega)
  have aligned : (distanceAddress initial n).toNat % 2 = 0 := by
    unfold distanceAddress
    apply aligned_add (n := 140 + 2 * n) _ (by omega) (by decide)
    have := entry.requestAligned
    omega
  have obs : observed v (sitePC base 43) (siteAt 43) = event base 43 (addr + (140 : BitVec 12).signExtend 64) := by
    have address : effectiveAddress v (siteAt 43) = addr + (140 : BitVec 12).signExtend 64 := by
      change (v.regs.get? .x5).getD 0 + (140 : BitVec 12).signExtend 64 = _
      rw [addressReg, Option.getD_some]
    simp only [observed, event, address]
  obtain ⟨r43, c43⟩ := c42.loadAt (j := 44) entry .x11 .x5 addr 140 true 2 (.inr (.inl rfl))
    addressRead rfl rfl ⟨requestLoan initial, by simp [inputs], imm.symm ▸ span⟩ (imm.symm ▸ aligned) obs
  change CallerReplay base (link initial) v [event base 43 (addr + (140 : BitVec 12).signExtend 64)]
    (writeAdvance base 43 v .x11 (extend_value true (mappedBytes (view p v) (addr + (140 : BitVec 12).signExtend 64) 2)) (sitePC base 44)) at r43
  change Cursor p initial base 44
    (writeAdvance base 43 v .x11 (extend_value true (mappedBytes (view p v) (addr + (140 : BitVec 12).signExtend 64) 2)) (sitePC base 44)) at c43
  have stable : mappedBytes (view p v) (distanceAddress initial n) 2 =
      mappedBytes (view p initial) (distanceAddress initial n) 2 :=
    read_stable entry c42.frame 2 ⟨requestLoan initial, by simp [inputs], span⟩
  rw [imm, stable] at r43 c43
  let w := writeAdvance base 43 v .x11 ((distanceWord p initial n).zeroExtend 64) (sitePC base 44)
  have positionRead : Gpr.read (prepared base 44 w) .x18 = some (nextDistance p initial n) := by
    simp (config := {decide := true}) only [w, v, u, prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, scan.position]
  obtain ⟨r44, c44⟩ := c43.sumAt (j := 45) entry .x10 .zero .x18 0 _ rfl positionRead rfl rfl
  let t := writeAdvance base 44 w .x10 (0#64 + nextDistance p initial n) (sitePC base 45)
  refine ⟨t, ?_, ⟨c44, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, rfl⟩
  · exact ((r41.append r42).append r43).append r44
  · simp (config := {decide := true}) only [t, w, v, u, prepared, Gpr.write, writeAdvance, read_put_other, scan.scratchReg]
  · simp (config := {decide := true}) only [t, w, v, u, prepared, Gpr.write, writeAdvance, read_put_other, scan.requestReg]
  · simp (config := {decide := true}) only [t, w, v, u, prepared, Gpr.write, writeAdvance, read_put_other, scan.bodyStart]
  · simp (config := {decide := true}) only [t, w, v, u, prepared, Gpr.write, writeAdvance, read_put_other, scan.position]
  · simp (config := {decide := true}) only [t, w, v, u, prepared, Gpr.write, writeAdvance, read_put_other, scan.index]
  · simp (config := {decide := true}) only [t, w, v, u, prepared, Gpr.write, writeAdvance, read_put_other, read_put]
    exact congrArg some (BitVec.zero_add _)
  · simp (config := {decide := true}) only [t, w, v, u, prepared, Gpr.write, writeAdvance, read_put_other, read_put]

end Discv5.RequestMessage.RISCV64
