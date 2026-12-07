import Proofs.Discv5RequestMessageRISCV64Dispatch
import Proofs.Discv5RequestMessageRISCV64InvokeUInt
import Proofs.Discv5RequestMessageEthLib

namespace Discv5.RequestMessage.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

def distanceBodySoFar (p : Placement) (s : Machine) (n : Nat) : List (BitVec 8) :=
  distanceBody ((distances p s).take n)

def nextDistance (p : Placement) (s : Machine) (n : Nat) : Address :=
  source s + BitVec.ofNat 64 (10 + (distanceBodySoFar p s n).length)

structure ScanCursor (p : Placement) (initial : Machine) (base : Address) (i : Fin 71) (s : Machine) (n : Nat) : Prop where
  cursor : Cursor p initial base i s
  scratchReg : s.regs.get? .x26 = some (scratch initial)
  requestReg : s.regs.get? .x9 = some (request initial)
  bodyStart : s.regs.get? .x19 = some (source initial + 9#64)
  position : s.regs.get? .x18 = some (nextDistance p initial n)
  index : s.regs.get? .x20 = some (BitVec.ofNat 64 n)

theorem findnode_start {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 36 s)
    (scratchReg : s.regs.get? .x26 = some (scratch initial))
    (requestReg : s.regs.get? .x9 = some (request initial))
    (payloadReg : s.regs.get? .x18 = some (source initial + 9#64)) :
    ∃ t, CallerReplay base (link initial) s [event base 36, event base 37, event base 38] t ∧
      ScanCursor p initial base 39 t 0 ∧ t.mem = s.mem := by
  let a := writeAdvance base 36 s .x19 (0#64 + (source initial + 9#64)) (sitePC base 37)
  have ready : Gpr.read (prepared base 36 s) .x18 = some (source initial + 9#64) :=
    (read_put_other s .nextPC .x18 _ (by decide)).trans payloadReg
  obtain ⟨r36, c36⟩ := cursor.sumAt (j := 37) entry .x19 .zero .x18 0 _ rfl ready rfl rfl
  have same : Gpr.read (prepared base 37 a) .x18 = some (source initial + 9#64) := by
    simp (config := {decide := true}) only [a, writeAdvance, Gpr.read, Gpr.write, prepared, read_put_other, payloadReg]
  obtain ⟨r37, c37⟩ := c36.addAt (j := 38) entry .x18 .x18 _ 1 same rfl rfl
  obtain ⟨r38, c38⟩ := c37.addAt (j := 39) entry .x20 .zero 0 0 rfl rfl rfl
  let b := writeAdvance base 37 a .x18 (source initial + 9#64 + (1 : BitVec 12).signExtend 64) (sitePC base 38)
  let t := writeAdvance base 38 b .x20 (0#64 + (0 : BitVec 12).signExtend 64) (sitePC base 39)
  refine ⟨t, (r36.append r37).append r38, ⟨c38, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · simp (config := {decide := true}) only [t, b, a, writeAdvance, Gpr.write, prepared, read_put_other, scratchReg]
  · simp (config := {decide := true}) only [t, b, a, writeAdvance, Gpr.write, prepared, read_put_other, requestReg]
  · simp (config := {decide := true}) only [t, b, a, writeAdvance, Gpr.write, prepared, read_put_other, read_put]
    exact congrArg some (BitVec.zero_add _)
  · simp (config := {decide := true}) only [t, b, writeAdvance, Gpr.write, prepared, read_put_other, read_put]
    change some (source initial + 9#64 + 1#64) = some (source initial + 10#64)
    rw [BitVec.add_assoc]
    rfl
  · simp (config := {decide := true}) only [t, writeAdvance, Gpr.write, prepared, read_put_other, read_put]

def distanceCountWord (p : Placement) (s : Machine) : Address :=
  ((view p s).byteAt (request s + 136#64)).zeroExtend 64

theorem count_word_nat (p : Placement) (s : Machine) : (distanceCountWord p s).toNat = distanceCount p s := by
  unfold distanceCountWord distanceCount
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt]
  have := ((view p s).byteAt (request s + 136#64)).isLt
  omega

theorem findnode_branch {p : Placement} {initial s : Machine} {base : Address} {n : Nat}
    (entry : Entry p initial base) (scan : ScanCursor p initial base 39 s n)
    (room : n ≤ distanceCount p initial) :
    let i : Fin 71 := if n = distanceCount p initial then 49 else 41
    ∃ t, CallerReplay base (link initial) s [event base 39 (request initial + 136#64), event base 40] t ∧
      ScanCursor p initial base i t n ∧ t.mem = s.mem := by
  intro target
  let c := scan.cursor
  have ready : Gpr.read (prepared base 39 s) .x9 = some (request initial) :=
    (read_put_other _ _ _ _ (by decide)).trans scan.requestReg
  have span := request_span entry (offset := 136) (width := 1) (by decide)
  have obs : observed s (sitePC base 39) (siteAt 39) = event base 39 (request initial + (136 : BitVec 12).signExtend 64) := by
    have addr : effectiveAddress s (siteAt 39) = request initial + (136 : BitVec 12).signExtend 64 := by
      change (s.regs.get? .x9).getD 0 + (136 : BitVec 12).signExtend 64 = _
      rw [scan.requestReg, Option.getD_some]
    simp only [observed, event, addr]
  obtain ⟨load, c40⟩ := c.loadAt (j := 40) entry .x5 .x9 (request initial) 136 true 1 (.inl rfl) ready
    rfl rfl ⟨requestLoan initial, by simp [inputs], span⟩ (Nat.mod_one _) obs
  have data : extend_value true (mappedBytes (view p s) (request initial + 136#64) 1) = distanceCountWord p initial := by
    have same := read_stable entry c.frame 1 ⟨requestLoan initial, by simp [inputs], span⟩
    change mappedBytes (view p s) (request initial + 136#64) 1 =
      mappedBytes (view p initial) (request initial + 136#64) 1 at same
    rw [same]
    rfl
  change CallerReplay base (link initial) s [event base 39 (request initial + 136#64)]
    (writeAdvance base 39 s .x5 (extend_value true (mappedBytes (view p s) (request initial + 136#64) 1)) (sitePC base 40)) at load
  change Cursor p initial base 40
    (writeAdvance base 39 s .x5 (extend_value true (mappedBytes (view p s) (request initial + 136#64) 1)) (sitePC base 40)) at c40
  rw [data] at load c40
  let loaded := writeAdvance base 39 s .x5 (distanceCountWord p initial) (sitePC base 40)
  have first : Gpr.read (prepared base 40 loaded) .x20 = some (BitVec.ofNat 64 n) := by
    simp (config := {decide := true}) only [loaded, prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, scan.index]
  have second : Gpr.read (prepared base 40 loaded) .x5 = some (distanceCountWord p initial) := by
    simp (config := {decide := true}) only [loaded, prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put]
  have nf : n < 2^64 := by
    have h := ((view p initial).byteAt (request initial + 136#64)).isLt
    change ((view p initial).byteAt (request initial + 136#64)).toNat < 256 at h
    unfold distanceCount at room
    omega
  have test : branchTest true (BitVec.ofNat 64 n) (distanceCountWord p initial) =
      decide (n = distanceCount p initial) := by
    have le : (distanceCountWord p initial).toNat ≤ (BitVec.ofNat 64 n).toNat ↔ n = distanceCount p initial := by
      rw [count_word_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nf]
      omega
    change decide (Int.ofNat (distanceCountWord p initial).toNat ≤ Int.ofNat (BitVec.ofNat 64 n).toNat) = _
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact Int.ofNat_le.trans le
  have edge : CallerReplay base (link initial) loaded [event base 40] (jumpTo loaded (sitePC base target)) ∧
      Cursor p initial base target (jumpTo loaded (sitePC base target)) := by
    by_cases done : n = distanceCount p initial
    · change _ ∧ Cursor p initial base target _
      simp only [target, done, if_true]
      exact c40.branchAt entry .x20 .x5 _ _ true true 26 first second rfl
        (test.trans (by simp only [done, decide_true])) rfl
    · simp only [target, done, if_false]
      exact c40.branchAt entry .x20 .x5 _ _ true false 26 first second rfl
        (test.trans (by simp only [done, decide_false])) rfl
  refine ⟨_, load.append edge.1, ⟨edge.2, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · simp (config := {decide := true}) only [jumpTo, loaded, prepared, writeAdvance, Gpr.write, read_put_other, scan.scratchReg]
  · simp (config := {decide := true}) only [jumpTo, loaded, prepared, writeAdvance, Gpr.write, read_put_other, scan.requestReg]
  · simp (config := {decide := true}) only [jumpTo, loaded, prepared, writeAdvance, Gpr.write, read_put_other, scan.bodyStart]
  · simp (config := {decide := true}) only [jumpTo, loaded, prepared, writeAdvance, Gpr.write, read_put_other, scan.position]
  · simp (config := {decide := true}) only [jumpTo, loaded, prepared, writeAdvance, Gpr.write, read_put_other, scan.index]

end Discv5.RequestMessage.RISCV64
