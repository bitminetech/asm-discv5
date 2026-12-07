import Proofs.Discv5RequestMessageRISCV64Dispatch
import Proofs.Discv5RequestMessageRISCV64InvokeUInt

namespace Discv5.RequestMessage.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

def pingArgumentsTrace (p : Placement) (s : Machine) (base : Address) : List Access :=
  [event base 29, event base 30 (scratch s + 8#64), event base 31 (context p s + 104#64)]

theorem ping_arguments {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 29 s)
    (scratchReg : s.regs.get? .x26 = some (scratch initial))
    (payloadReg : s.regs.get? .x18 = some (source initial + 9#64)) :
    ∃ t, CallerReplay base (link initial) s (pingArgumentsTrace p initial base) t ∧
      Cursor p initial base 32 t ∧ t.regs.get? .x26 = some (scratch initial) ∧
      t.regs.get? .x10 = some (source initial + 9#64) ∧ t.regs.get? .x11 = some (sequence p initial) ∧
      t.mem = s.mem := by
  let t29 := writeAdvance base 29 s .x10 (0#64 + (source initial + 9#64)) (sitePC base 30)
  have payloadRead : Gpr.read (prepared base 29 s) .x18 = some (source initial + 9#64) :=
    (read_put_other s .nextPC .x18 _ (by decide)).trans payloadReg
  obtain ⟨r29, c29⟩ := cursor.sumAt (j := 30) entry .x10 .zero .x18 0 _ rfl payloadRead rfl rfl
  let t30 := writeAdvance base 30 t29 .x5 (context p initial) (sitePC base 31)
  have scratchKnown : t29.regs.get? .x26 = some (scratch initial) := by
    simp (config := {decide := true}) only [t29, writeAdvance, Gpr.write, prepared, read_put_other, scratchReg]
  have scratchRead : Gpr.read (prepared base 30 t29) .x26 = some (scratch initial) :=
    (read_put_other t29 .nextPC .x26 _ (by decide)).trans scratchKnown
  have scratchAlignment : (scratch initial + 8#64).toNat % 8 = 0 :=
    aligned_add entry.scratchAligned (n := 8) (by decide) (by decide)
  have stateObs : observed t29 (sitePC base 30) (siteAt 30) = event base 30 (scratch initial + (8 : BitVec 12).signExtend 64) := by
    have address : effectiveAddress t29 (siteAt 30) = scratch initial + (8 : BitVec 12).signExtend 64 := by
      change (t29.regs.get? .x26).getD 0 + (8 : BitVec 12).signExtend 64 = _
      rw [scratchKnown, Option.getD_some]
    simp only [observed, event, address]
  have stateSpan := scratch_slot entry
  obtain ⟨r30, c30⟩ := c29.loadAt (j := 31) entry .x5 .x26 (scratch initial) 8 false 8
    (.inr (.inr rfl)) scratchRead rfl rfl ⟨stateLoan initial, by simp [inputs], stateSpan⟩ scratchAlignment stateObs
  have stateWord : extend_value false (mappedBytes (view p t29) (scratch initial + 8#64) 8) = context p initial := by
    have same := read_stable entry c29.frame 8 ⟨stateLoan initial, by simp [inputs], stateSpan⟩
    change mappedBytes (view p t29) (scratch initial + 8#64) 8 = mappedBytes (view p initial) (scratch initial + 8#64) 8 at same
    rw [same]
    exact BitVec.signExtend_eq _
  change CallerReplay base (link initial) t29 [event base 30 (scratch initial + 8#64)]
    (writeAdvance base 30 t29 .x5 (extend_value false (mappedBytes (view p t29) (scratch initial + 8#64) 8)) (sitePC base 31)) at r30
  change Cursor p initial base 31 (writeAdvance base 30 t29 .x5
    (extend_value false (mappedBytes (view p t29) (scratch initial + 8#64) 8)) (sitePC base 31)) at c30
  rw [stateWord] at r30 c30
  have contextKnown : t30.regs.get? .x5 = some (context p initial) := by
    simp (config := {decide := true}) only [t30, writeAdvance, Gpr.write, prepared, read_put_other, read_put]
  have contextRead : Gpr.read (prepared base 31 t30) .x5 = some (context p initial) :=
    (read_put_other t30 .nextPC .x5 _ (by decide)).trans contextKnown
  have contextAlignment : (context p initial + 104#64).toNat % 8 = 0 :=
    aligned_add entry.contextAligned (n := 104) (by decide) (by decide)
  have seqObs : observed t30 (sitePC base 31) (siteAt 31) = event base 31 (context p initial + (104 : BitVec 12).signExtend 64) := by
    have address : effectiveAddress t30 (siteAt 31) = context p initial + (104 : BitVec 12).signExtend 64 := by
      change (t30.regs.get? .x5).getD 0 + (104 : BitVec 12).signExtend 64 = _
      rw [contextKnown, Option.getD_some]
    simp only [observed, event, address]
  have seqSpan := sequence_slot entry
  obtain ⟨r31, c31⟩ := c30.loadAt (j := 32) entry .x11 .x5 (context p initial) 104 false 8
    (.inr (.inr rfl)) contextRead rfl rfl ⟨sequenceLoan p initial, by simp [inputs], seqSpan⟩ contextAlignment seqObs
  have seqWord : extend_value false (mappedBytes (view p t30) (context p initial + 104#64) 8) = sequence p initial := by
    have same := read_stable entry c30.frame 8 ⟨sequenceLoan p initial, by simp [inputs], seqSpan⟩
    change mappedBytes (view p t30) (context p initial + 104#64) 8 = mappedBytes (view p initial) (context p initial + 104#64) 8 at same
    rw [same]
    exact BitVec.signExtend_eq _
  change CallerReplay base (link initial) t30 [event base 31 (context p initial + 104#64)]
    (writeAdvance base 31 t30 .x11 (extend_value false (mappedBytes (view p t30) (context p initial + 104#64) 8)) (sitePC base 32)) at r31
  change Cursor p initial base 32 (writeAdvance base 31 t30 .x11
    (extend_value false (mappedBytes (view p t30) (context p initial + 104#64) 8)) (sitePC base 32)) at c31
  rw [seqWord] at r31 c31
  let final := writeAdvance base 31 t30 .x11 (sequence p initial) (sitePC base 32)
  refine ⟨final, ?_, c31, ?_, ?_, ?_, rfl⟩
  · exact (r29.append r30).append r31
  · simp (config := {decide := true}) only [final, t30, t29, writeAdvance, Gpr.write, prepared, read_put_other, scratchReg]
  · simp (config := {decide := true}) only [final, t30, t29, writeAdvance, Gpr.write, prepared, read_put_other, read_put]
    exact congrArg some (BitVec.zero_add _)
  · simp (config := {decide := true}) only [final, t30, t29, writeAdvance, Gpr.write, prepared, read_put_other, read_put]

theorem ping_payload {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 29 s)
    (checked : Equal RLPUInt.RISCV64.requirements)
    (scratchReg : s.regs.get? .x26 = some (scratch initial))
    (payloadReg : s.regs.get? .x18 = some (source initial + 9#64)) :
    let bytes := RLPUInt.ethlibReference (sequence p initial)
    ∃ a child after t trace,
      CallerReplay base (link initial) s
        (pingArgumentsTrace p initial base ++ [callEvent base 32]) child ∧
      RLPUInt.RISCV64.Completed (storeLayout p) (uintTarget base) child after trace ∧
      CallerReplay base (link initial) after [event base 33, event base 34, event base 35] t ∧
      Cursor p initial base 54 t ∧ t.regs.get? .x26 = some (scratch initial) ∧
      t.regs.get? .x11 = some 1#64 ∧
      t.regs.get? .x12 = some (source initial + BitVec.ofNat 64 (9 + bytes.length)) ∧
      t.mem = (StoreBE.RISCV64.outputMemory (storeLayout p) a (source initial + 9#64) bytes).mem ∧ a.mem = s.mem ∧
      trace.length ≤ 74 ∧ trace = uintTrace (uintTarget base) (source initial + 9#64) (sequence p initial) ∧
      TraceGranted p initial base ((uintTrace (uintTarget base) (source initial + 9#64) (sequence p initial)).map uintAccess) := by
  intro bytes
  obtain ⟨a, ready, cursor32, scratchA, ptr, scalar, same⟩ := ping_arguments entry cursor scratchReg payloadReg
  have bound : bytes.length ≤ 9 := by
    change (RLPUInt.ethlibReference (sequence p initial)).length ≤ 9
    rw [RLPUInt.ethlibReference_eq]
    exact RLPUInt.reference_bound _
  obtain ⟨child, after, trace, jal, completed, cursor33, count, returned, memory, kept, canonical, granted⟩ :=
    invoke_uint (j := 33) entry cursor32 checked 9 (sequence p initial) (by change 9 + bytes.length ≤ 37; omega)
      ptr scalar rfl (-9092) rfl (ping_call_target base)
  let out := source initial + BitVec.ofNat 64 (9 + bytes.length)
  have sum : source initial + 9#64 + BitVec.ofNat 64 bytes.length = out := by
    rw [BitVec.add_assoc, show 9#64 = BitVec.ofNat 64 9 from rfl, ← BitVec.ofNat_add]
  have outRead : Gpr.read (prepared base 33 after) .x10 = some out := by
    have reg : after.regs.get? .x10 = some (source initial + 9#64 + BitVec.ofNat 64 bytes.length) := returned
    exact (read_put_other _ _ _ _ (by decide)).trans (reg.trans (congrArg some sum))
  let t33 := writeAdvance base 33 after .x12 (0#64 + out) (sitePC base 34)
  let t34 := writeAdvance base 34 t33 .x11 (0#64 + (1 : BitVec 12).signExtend 64) (sitePC base 35)
  obtain ⟨r33, c33⟩ := cursor33.sumAt (j := 34) entry .x12 .zero .x10 0 out rfl outRead rfl rfl
  obtain ⟨r34, c34⟩ := c33.addAt (j := 35) entry .x11 .zero 0 1 rfl rfl rfl
  obtain ⟨r35, c35⟩ := c34.jumpAt (j := 54) entry 54 rfl rfl
  refine ⟨a, child, after, jumpTo t34 (sitePC base 54), trace, ready.append jal, completed, ?_, c35, ?_, ?_, ?_, memory, same, count, canonical, granted⟩
  · exact (r33.append r34).append r35
  · simp (config := {decide := true}) only [jumpTo, t34, t33, writeAdvance, Gpr.write, prepared, read_put_other]
    exact (kept .x26 rfl (by decide)).trans scratchA
  · simp (config := {decide := true}) only [jumpTo, t34, t33, writeAdvance, Gpr.write, prepared, read_put_other, read_put]
  · simp (config := {decide := true}) only [jumpTo, t34, t33, writeAdvance, Gpr.write, prepared, read_put_other, read_put]
    exact congrArg some (BitVec.zero_add _)

end Discv5.RequestMessage.RISCV64
