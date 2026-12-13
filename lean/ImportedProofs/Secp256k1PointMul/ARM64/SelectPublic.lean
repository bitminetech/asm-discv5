import ImportedProofs.Secp256k1PointMul.ARM64.Select

namespace Discv5.Imported.Secp256k1PointMul.ARM64

open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents writeWords_canRead writeWords_canWrite)

def selectTrace (pc sp cand : Word) (i : Fin 12) : List InstructionObservation :=
  let l := sp + wordOffset i.val
  let r := cand + wordOffset i.val
  [⟨pc, pc + 4#64, sp, sp, [⟨false, l, 8⟩]⟩,
    ⟨pc + 4#64, pc + 8#64, sp, sp, [⟨false, r, 8⟩]⟩,
    ⟨pc + 8#64, pc + 12#64, sp, sp, []⟩,
    ⟨pc + 12#64, pc + 16#64, sp, sp, []⟩,
    ⟨pc + 16#64, pc + 20#64, sp, sp, []⟩,
    ⟨pc + 20#64, pc + 24#64, sp, sp, [⟨true, l, 8⟩]⟩,
    ⟨pc + 24#64, pc + 28#64, sp, sp, []⟩,
    ⟨pc + 28#64, pc + 32#64, sp, sp, []⟩,
    ⟨pc + 32#64, pc + (if i.val + 1 < 12 then 0#64 else 36#64), sp, sp, []⟩]

private theorem indexBump (i : Fin 12) : wordOffset i.val + 8#64 = wordOffset (i.val + 1) := by
  unfold wordOffset
  rw [Nat.mul_succ, BitVec.ofNat_add]

private theorem selectFlag (i : Fin 12) :
    Arm64.ConditionHolds .CC (Arm64.AddWithCarry64 (wordOffset (i.val + 1)) 18446744073709551519#64 true).2 =
      decide (i.val + 1 < 12) := by revert i; decide +kernel

set_option maxRecDepth 20000 in
set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 6000000 in
theorem selectWord_observes (s : Arm64.State) (i : Fin 12) (ready : SelectGrant s)
    (cursor : s.readReg64 .x9 = wordOffset i.val) :
    decodedEvents selectCode s = selectTrace s.pc s.sp (s.readReg64 .x11) i := by
  obtain ⟨aligned, left, right, write⟩ := ready
  unfold Arm64.State.spAligned at aligned
  have idx : s.regs.regs 9#5 = wordOffset i.val := cursor
  simp (config := {decide := true}) [selectAddress, selectOther, Arm64.State.readReg64, Arm64.RegFile.read,
    idx] at left right write
  by_cases more : i.val + 1 < 12 <;>
    simp (config := {decide := true}) [decodedEvents, selectTrace, instructionObservation, dataAccesses,
      selectCode, selectionLatch, Arm64.execInstWithSvc, Arm64.execLdr, Arm64.execStr, Arm64.execLogicalShift,
      Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      Arm64.evalAddrMode, Arm64.extendVal, Arm64.State.spAligned, Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.State.readReg, Arm64.State.readReg64,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setPC,
      Arm64.State.setMem, Arm64.State.setPState, Arm64.RegFile.read, Arm64.RegFile.write,
      Arm64.Memory.readSized, Arm64.Memory.writeSized, Arm64.MemWidth.bytes,
      addWithCarry64_add, aligned, left, right, write, idx, indexBump, selectFlag, more, BitVec.add_assoc]

theorem selectWord_public {s t : Arm64.State} {i : Fin 12}
    (left : SelectGrant s) (right : SelectGrant t)
    (si : s.readReg64 .x9 = wordOffset i.val) (ti : t.readReg64 .x9 = wordOffset i.val)
    (pc : s.pc = t.pc) (stack : s.sp = t.sp) (candidate : s.readReg64 .x11 = t.readReg64 .x11) :
    decodedEvents selectCode s = decodedEvents selectCode t := by
  rw [selectWord_observes s i left si, selectWord_observes t i right ti, pc, stack, candidate]


private theorem grants {s : Arm64.State} {bit : Bool} (ready : SelectInput s bit) (n : Fin 12) :
    SelectGrant (selectPrefix s n.val) := by
  let mid := selectPrefix s n.val
  have before := selectPrefix_effect s bit ready n.val n.isLt.le
  have lhs : selectAddress mid = s.sp + wordOffset n.val := by rw [selectAddress, before.stack, before.cursor]
  have rhs : selectOther mid = s.sp + 96#64 + wordOffset n.val := by
    rw [selectOther, before.candidate, ready.candidate, before.cursor]
    rfl
  constructor
  · unfold Arm64.State.spAligned
    rw [before.stack]
    exact ready.aligned
  · rw [lhs, before.memory]
    exact writeWords_canRead _ _ _ _ _ _ (ready.readable n)
  · rw [rhs, before.memory]
    exact writeWords_canRead _ _ _ _ _ _ (ready.right n)
  · rw [lhs, before.memory, writeWords_canWrite]
    exact ready.write n

theorem select_public {s t : Arm64.State} {x y : Bool} (left : SelectInput s x) (right : SelectInput t y)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (n : Nat) (fits : n ≤ 12) :
    selectEvents s n = selectEvents t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let i : Fin 12 := ⟨n, by omega⟩
    have ls := selectPrefix_effect s x left n i.isLt.le
    have rs := selectPrefix_effect t y right n i.isLt.le
    rw [selectEvents, selectEvents, ih i.isLt.le]
    congr 1
    apply selectWord_public (i := i) (grants left i) (grants right i) ls.cursor rs.cursor
    · rw [ls.pc, rs.pc, pc]
    · exact ls.stack.trans (sp.trans rs.stack.symm)
    · rw [ls.candidate, rs.candidate, left.candidate, right.candidate, sp]

end Discv5.Imported.Secp256k1PointMul.ARM64
