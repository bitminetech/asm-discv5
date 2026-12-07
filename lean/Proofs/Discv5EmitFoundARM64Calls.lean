import Proofs.Discv5EmitFoundARM64Copy

namespace Discv5.EmitFound.ARM64

open Arm64 Discv5.Baseline

set_option maxRecDepth 5000

theorem id_spec {actual : Nat} {s v : State} (entry : Entry actual s)
    (output : v.readReg64 .x0 = (actionBytes s).base)
    (scratchReg : v.readReg64 (.gpr 28) = scratch s)
    (live : v.status = .Running) (sp : v.sp = (stack s).base) :
    CopySpec s (idEntry s v) (idLoan s) 16 23 := by
  refine ⟨rfl, ?_, ?_, rfl, rfl, live, sp, ?_, by decide, id_valid entry, entry.idRead, by simp [readRegions]⟩
  · change v.readReg64 .x0 + 16#64 = _
    rw [output]
  · change v.readReg64 (.gpr 28) + 2264#64 = scratch s + 2264#64
    rw [scratchReg]
  · change 16 + 32 ≤ length (cachedLength s)
    have h := (record_length_bounds (cachedLength s)).1
    omega

theorem record_spec {actual : Nat} {s v : State} (entry : Entry actual s)
    (output : v.readReg64 (.gpr 21) = (actionBytes s).base)
    (listReg : v.readReg64 (.gpr 19) = byteList s)
    (lengthReg : v.readReg64 (.gpr 20) = s.mem.read64 (lengthField s))
    (live : v.status = .Running) (sp : v.sp = (stack s).base) :
    CopySpec s (copyEntryState s v) (input s) 56 28 := by
  refine ⟨rfl, ?_, ?_, congrArg BitVec.toNat lengthReg, rfl, live, sp,
    (record_length_bounds _).1, by decide, input_valid entry, entry.inputRead, by simp [readRegions]⟩
  · change v.readReg64 (.gpr 21) + 56#64 = _
    rw [output]
  · change v.readReg64 (.gpr 19) + cachedOffset s = byteList s + cachedOffset s
    rw [listReg]

theorem copy_keep_gpr {a b : State} (kept : Discv5.Copy.ARM64.kept a = Discv5.Copy.ARM64.kept b)
    (r : BitVec 5) (safe : ¬(r = 0#5 ∨ r = 1#5 ∨ r = 2#5 ∨ r = 3#5)) :
    a.readReg64 (.gpr r) = b.readReg64 (.gpr r) := by
  have read := congrArg (fun s : State => s.regs.read r) kept
  change (if r = 0#5 ∨ r = 1#5 ∨ r = 2#5 ∨ r = 3#5 then 0 else a.regs.read r) =
    (if r = 0#5 ∨ r = 1#5 ∨ r = 2#5 ∨ r = 3#5 then 0 else b.regs.read r) at read
  rw [if_neg safe, if_neg safe] at read
  change (if r == 31#5 then 0#64 else a.regs.read r) = (if r == 31#5 then 0#64 else b.regs.read r)
  rw [read]

theorem id_keeps {s v w : State} (kept : Discv5.Copy.ARM64.kept w = Discv5.Copy.ARM64.kept (idEntry s v))
    (output : v.readReg64 .x0 = (actionBytes s).base) (listReg : v.readReg64 (.gpr 19) = byteList s)
    (lengthReg : v.readReg64 (.gpr 20) = s.mem.read64 (lengthField s)) :
    w.readReg64 (.gpr 21) = (actionBytes s).base ∧ w.readReg64 (.gpr 19) = byteList s ∧
      w.readReg64 (.gpr 20) = s.mem.read64 (lengthField s) := by
  exact ⟨(copy_keep_gpr kept 21 (by decide)).trans output,
    (copy_keep_gpr kept 19 (by decide)).trans listReg,
    (copy_keep_gpr kept 20 (by decide)).trans lengthReg⟩

end Discv5.EmitFound.ARM64
