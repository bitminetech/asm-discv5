import Proofs.Discv5RequestMessageRISCV64Scalar

namespace Discv5.RequestMessage.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement push_pc push_sp push_mem)

set_option maxRecDepth 4096

theorem push_cursor {p : Placement} {initial : Machine} {base : Address} (entry : Entry p initial base) :
    Cursor p initial base 14 (pushState p initial base 13) := by
  refine ⟨prologue_frame entry 13 (by decide), push_pc p initial base 13, push_sp p initial base 13, ?_⟩
  intro address _
  exact congrArg (fun mem => mem[(p.physical address).toNat]?) (push_mem p initial base 13)

theorem enter_arguments {p : Placement} {initial : Machine} {base : Address}
    (entry : Entry p initial base) :
    ∃ t, CallerReplay base (link initial) initial
      (spillsTrace initial base 13 (by decide) ++ [event base 14, event base 15, event base 16, event base 17, event base 18]) t ∧
      Cursor p initial base 19 t ∧ t.regs.get? .x26 = some (scratch initial) ∧
      t.regs.get? .x9 = some (request initial) ∧ t.regs.get? .x18 = some (source initial) := by
  let saved := pushState p initial base 13
  have cursor := push_cursor entry
  let t14 := writeAdvance base 14 saved .x26 (0#64 + scratch initial) (sitePC base 15)
  let t15 := writeAdvance base 15 t14 .x9 (0#64 + request initial) (sitePC base 16)
  let t16 := writeAdvance base 16 t15 .x17 12288#64 (sitePC base 17)
  let t17 := writeAdvance base 17 t16 .x17 (12288#64 + (-1272 : BitVec 12).signExtend 64) (sitePC base 18)
  have scratchRead : Gpr.read (prepared base 14 saved) .x10 = some (scratch initial) := by
    simp (config := {decide := true}) only [Gpr.read, prepared, read_put_other]
    exact (push_argument p initial base 13 .x10 (.inl rfl)).trans entry.scratchReg
  obtain ⟨s14, c14⟩ := cursor.sumAt (j := 15) entry .x26 .zero .x10 0 (scratch initial) rfl scratchRead rfl rfl
  have requestRead : Gpr.read (prepared base 15 t14) .x11 = some (request initial) := by
    simp (config := {decide := true}) only [Gpr.read, prepared, t14, writeAdvance, Gpr.write, read_put_other]
    exact (push_argument p initial base 13 .x11 (.inr (.inl rfl))).trans entry.requestReg
  obtain ⟨s15, c15⟩ := c14.sumAt (j := 16) entry .x9 .zero .x11 0 (request initial) rfl requestRead rfl rfl
  obtain ⟨s16, c16⟩ := c15.upperAt (j := 17) entry .x17 3 rfl rfl
  have high : Gpr.read (prepared base 17 t16) .x17 = some (12288#64) := by
    simp (config := {decide := true}) only [Gpr.read, prepared, t16, writeAdvance, Gpr.write, read_put_other, read_put]
  obtain ⟨s17, c17⟩ := c16.addAt (j := 18) entry .x17 .x17 (12288#64) (-1272) high rfl rfl
  have a : Gpr.read (prepared base 18 t17) .x26 = some (scratch initial) := by
    simp (config := {decide := true}) only [Gpr.read, prepared, t17, t16, t15, t14, writeAdvance,
      Gpr.write, read_put_other, read_put, BitVec.zero_add]
  have b : Gpr.read (prepared base 18 t17) .x17 = some (BitVec.ofNat 64 MsgFinish.payloadOffset) := by
    simp (config := {decide := true}) only [Gpr.read, prepared, t17, writeAdvance, Gpr.write, read_put_other, read_put]
  obtain ⟨s18, c18⟩ := c17.sumAt (j := 19) entry .x18 .x26 .x17 (scratch initial) _ a b rfl rfl
  refine ⟨_, ?_, c18, ?_, ?_, ?_⟩
  · simpa only [List.append_assoc, List.singleton_append] using
      (((((pushes entry 13 (by decide)).append s14).append s15).append s16).append s17).append s18
  · simp (config := {decide := true}) only [writeAdvance, Gpr.write, prepared, read_put_other, read_put]
    exact congrArg some (BitVec.zero_add _)
  · simp (config := {decide := true}) only [writeAdvance, Gpr.write, prepared, read_put_other, read_put]
    exact congrArg some (BitVec.zero_add _)
  · simp (config := {decide := true}) only [source, writeAdvance, Gpr.write, prepared, read_put_other, read_put]

end Discv5.RequestMessage.RISCV64
