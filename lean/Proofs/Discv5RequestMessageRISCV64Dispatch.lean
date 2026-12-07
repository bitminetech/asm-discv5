import Proofs.Discv5RequestMessageRISCV64Identifier
import Proofs.Discv5RequestMessageRISCV64Control

namespace Discv5.RequestMessage.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

def armStart (p : Placement) (s : Machine) : Fin 71 :=
  if requestType p s = 1#8 then 29 else 36

def dispatchTrace (s : Machine) (base : Address) : List Access :=
  [event base 25, event base 26 (request s + 125#64), event base 27, event base 28]

theorem dispatch {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 25 s)
    (scratchReg : s.regs.get? .x26 = some (scratch initial))
    (requestReg : s.regs.get? .x9 = some (request initial))
    (payloadReg : s.regs.get? .x18 = some (source initial)) :
    ∃ t, CallerReplay base (link initial) s (dispatchTrace initial base) t ∧
      Cursor p initial base (armStart p initial) t ∧
      t.regs.get? .x26 = some (scratch initial) ∧ t.regs.get? .x9 = some (request initial) ∧
      t.regs.get? .x18 = some (source initial + 9#64) ∧ t.mem = s.mem := by
  have ready : Gpr.read (prepared base 25 s) .x18 = some (source initial) :=
    (read_put_other s .nextPC .x18 _ (by decide)).trans payloadReg
  let t25 := writeAdvance base 25 s .x18 (source initial + (9 : BitVec 12).signExtend 64) (sitePC base 26)
  obtain ⟨r25, c25⟩ := cursor.addAt (j := 26) entry .x18 .x18 (source initial) 9 ready rfl rfl
  have req : t25.regs.get? .x9 = some (request initial) := by
    simp (config := {decide := true}) only [t25, writeAdvance, Gpr.write, prepared, read_put_other, requestReg]
  have off : (125 : BitVec 12).signExtend 64 = 125#64 := rfl
  have span := request_span entry (offset := 125) (width := 1) (by decide)
  have lifted : Gpr.read (prepared base 26 t25) .x9 = some (request initial) :=
    (read_put_other t25 .nextPC .x9 _ (by decide)).trans req
  have obs : observed t25 (sitePC base 26) (siteAt 26) = event base 26 (request initial + (125 : BitVec 12).signExtend 64) := by
    have address : effectiveAddress t25 (siteAt 26) = request initial + (125 : BitVec 12).signExtend 64 := by
      change (t25.regs.get? .x9).getD 0 + (125 : BitVec 12).signExtend 64 = _
      rw [req, Option.getD_some]
    simp only [observed, event, address]
  have stable := read_stable entry c25.frame 1 ⟨requestLoan initial, by simp [inputs], span⟩
  have value : extend_value true (mappedBytes (view p t25) (request initial + 125#64) 1) =
      (requestType p initial).zeroExtend 64 := by
    change mappedBytes (view p t25) (request initial + 125#64) 1 =
      mappedBytes (view p initial) (request initial + 125#64) 1 at stable
    rw [stable]
    rfl
  obtain ⟨r26, c26⟩ := c25.loadAt (j := 27) entry .x5 .x9 (request initial) 125 true 1 (.inl rfl)
    lifted rfl rfl ⟨requestLoan initial, by simp [inputs], span⟩ (Nat.mod_one _) obs
  change CallerReplay base (link initial) t25 [event base 26 (request initial + 125#64)]
    (writeAdvance base 26 t25 .x5
      (extend_value true (mappedBytes (view p t25) (request initial + 125#64) 1)) (sitePC base 27)) at r26
  change Cursor p initial base 27 (writeAdvance base 26 t25 .x5
    (extend_value true (mappedBytes (view p t25) (request initial + 125#64) 1)) (sitePC base 27)) at c26
  rw [value] at r26 c26
  let t26 := writeAdvance base 26 t25 .x5 ((requestType p initial).zeroExtend 64) (sitePC base 27)
  let t27 := writeAdvance base 27 t26 .x17 (0#64 + (1 : BitVec 12).signExtend 64) (sitePC base 28)
  obtain ⟨r27, c27⟩ := c26.addAt (j := 28) entry .x17 .zero 0 1 rfl rfl rfl
  have left : Gpr.read (prepared base 28 t27) .x5 = some ((requestType p initial).zeroExtend 64) := by
    simp (config := {decide := true}) only [t27, t26, writeAdvance, Gpr.read, Gpr.write, prepared, read_put_other, read_put]
  have right : Gpr.read (prepared base 28 t27) .x17 = some 1#64 := by
    simp (config := {decide := true}) only [t27, writeAdvance, Gpr.read, Gpr.write, prepared, read_put_other, read_put]
  have zeroInj : (requestType p initial).zeroExtend 64 = 1#64 ↔ requestType p initial = 1#8 := by
    constructor
    · intro eq
      have low := congrArg (fun a : Address => a.toNat) eq
      change ((requestType p initial).setWidth 64).toNat = 1 at low
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (requestType p initial).isLt; omega)] at low
      apply BitVec.eq_of_toNat_eq
      exact low
    · intro eq
      rw [eq]
      rfl
  have test : branchTest false ((requestType p initial).zeroExtend 64) 1#64 =
      !(decide (requestType p initial = 1#8)) := by
    unfold branchTest
    change Bool.not (((requestType p initial).zeroExtend 64) == 1#64) = _
    congr 1
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq]
    exact zeroInj
  have path : CallerReplay base (link initial) t27 [event base 28] (jumpTo t27 (sitePC base (armStart p initial))) ∧
      Cursor p initial base (armStart p initial) (jumpTo t27 (sitePC base (armStart p initial))) := by
    by_cases ping : requestType p initial = 1#8
    · simp only [armStart, ping, if_true]
      exact c27.branchAt entry .x5 .x17 _ _ false false 24 left right rfl (test.trans (by simp only [ping, decide_true, Bool.not_true])) rfl
    · simp only [armStart, ping, if_false]
      exact c27.branchAt entry .x5 .x17 _ _ false true 24 left right rfl (test.trans (by simp only [ping, decide_false, Bool.not_false])) rfl
  refine ⟨_, ?_, path.2, ?_, ?_, ?_, rfl⟩
  · simpa only [dispatchTrace, List.singleton_append] using (((r25.append r26).append r27).append path.1)
  · simp (config := {decide := true}) only [jumpTo, t27, t26, t25, writeAdvance, Gpr.write, prepared, read_put_other, scratchReg]
  · simp (config := {decide := true}) only [jumpTo, t27, t26, t25, writeAdvance, Gpr.write, prepared, read_put_other, requestReg]
  · simp (config := {decide := true}) only [jumpTo, t27, t26, t25, writeAdvance, Gpr.write, prepared, read_put_other, read_put]
    rfl

end Discv5.RequestMessage.RISCV64
