import ImportedProofs.Discv5ENRDecode.ARM64FieldFrame
import ImportedProofs.Discv5ENRDecode.ARM64PairAdvance
import ImportedProofs.Discv5ENRDecode.ARM64PairPublish

namespace Discv5.ENRDecode.ARM64
open Arm64 Image
open Discv5.Zero.ARM64 (Within)
open Crypto.ARM64.Imported (codeLoaded_iff)
open Discv5.ENREndpoint.ARM64 (canRead_same read64_same slice_inside)

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

def pairDispatchState (base : BitVec 64) (s : State) : State :=
  let r := (s.writeReg64 .x10 (pairSpanOffset s)).writeReg64 .x11 (pairSpanWidth s)
  dispatchAddress base (r.setMem (pairSlotMemory base s))

structure PairContinueAccess (base : BitVec 64) (target : Callee → BitVec 64) (s : State) : Prop where
  slot : PairSlotAccess base target s
  keyTable : KeyTableLoaded base (pairSlotMemory base s)
  fieldValue : s.mem.read64 (s.readReg64 .x12) = 1#64 → FieldValueAccess base target (pairDispatchState base s)
  fieldKey : (pairSlotMemory base s).canRead (s.readReg64 .x14) (s.readReg64 .x15).toNat = true
  advanceRead : (pairSlotMemory base s).canRead (pairNextValueRow s + 24#64) 8 = true
  advanceSeparate : ∀ i < 8,
    ¬ Within (s.readReg64 .x21) 136 (pairNextValueRow s + 24#64 + BitVec.ofNat 64 i)

def pairContinuedMemory (base : BitVec 64) (s : State) : Memory :=
  if s.mem.read64 (s.readReg64 .x12) = 1#64 then stringFieldMemory (pairDispatchState base s)
  else pairSlotMemory base s

def pairContinuedRejected (base : BitVec 64) (s : State) : Prop :=
  s.mem.read64 (s.readReg64 .x12) = 1#64 ∧ stringFieldRejected (pairDispatchState base s)

instance (base : BitVec 64) (s : State) : Decidable (pairContinuedRejected base s) := by
  unfold pairContinuedRejected
  infer_instance

def pairContinuedMask (base : BitVec 64) (s : State) : BitVec 64 :=
  if s.mem.read64 (s.readReg64 .x12) = 1#64 then stringFieldMask (pairDispatchState base s)
  else s.readReg64 .x28

structure PairContinueResult (base : BitVec 64) (s t : State) : Prop where
  pc : t.pc = (base + if pairContinuedRejected base s then 0x494 else 0x12c)
  memory : t.mem = pairContinuedMemory base s
  stack : t.sp = s.sp
  status : t.status = .Running
  code : t.readReg64 .x0 = 4
  mask : t.readReg64 .x28 = pairContinuedMask base s
  regs : ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 26 → r ≠ 25#5 →
    t.readReg64 (.gpr r) = s.readReg64 (.gpr r)
  cursor : ¬ pairContinuedRejected base s →
    t.readReg64 .x25 = pairNextValueIndex s + (pairSlotMemory base s).read64 (pairNextValueRow s + 24#64)
  count : ¬ pairContinuedRejected base s → t.readReg64 .x27 = s.readReg64 .x27 + 1

private theorem restoreFieldAccess {base : BitVec 64} {target : Callee → BitVec 64} {a b : State}
    (mem : a.mem = b.mem) (sp : a.sp = b.sp)
    (value : a.readReg64 .x10 = b.readReg64 .x10) (width : a.readReg64 .x11 = b.readReg64 .x11)
    (output : a.readReg64 .x21 = b.readReg64 .x21) (h : FieldValueAccess base target b) :
    FieldValueAccess base target a := by
  constructor
  · simpa only [value, width] using h.valueExtent
  · simpa only [mem, value, width] using h.valueReadable
  · simpa only [mem, value, width] using h.valueBytes
  · simpa only [mem, output] using h.outputWritable
  · simpa only [mem, output] using h.presenceReadable
  · simpa only [output] using h.callerSeparate
  · exact mem.symm ▸ h.loadImage
  · exact h.loadExtent
  · exact sp.symm ▸ h.stackAligned
  · exact h.returnAligned
  · exact mem.symm ▸ h.copyImage
  · exact h.copyReturnSeparate
  · simpa only [output] using h.copyCodeSeparate
  · simpa only [value, width, output] using h.copyBuffersSeparate

private theorem fieldCase_eq {a b : State} (mem : a.mem = b.mem)
    (key : a.readReg64 .x14 = b.readReg64 .x14) (keyWidth : a.readReg64 .x15 = b.readReg64 .x15)
    (value : a.readReg64 .x10 = b.readReg64 .x10) (width : a.readReg64 .x11 = b.readReg64 .x11) :
    fieldCase a = fieldCase b := by
  simp only [fieldCase, wireKey3, key, keyWidth, value, width, mem]
  rfl

private theorem fieldMemory_eq {a b : State} (fc : fieldCase a = fieldCase b)
    (mem : a.mem = b.mem) (key : a.readReg64 .x14 = b.readReg64 .x14)
    (value : a.readReg64 .x10 = b.readReg64 .x10) (width : a.readReg64 .x11 = b.readReg64 .x11)
    (output : a.readReg64 .x21 = b.readReg64 .x21) :
    stringFieldMemory a = stringFieldMemory b := by
  rw [stringFieldMemory, stringFieldMemory, fc]
  cases h : fieldCase b <;> simp only
  all_goals
    try exact mem
    try simp (config := {decide := true}) [ipv4FieldMemory, ipv6FieldMemory, portFieldMemory,
      secpFieldMemory, portValueValid, isIPv4, State.readReg32, Reg.x9, Reg.x10, Reg.x11, Reg.x21, mem, key,
      value, width, output]

theorem continuePair {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    {copyImm : BitVec 26} {loadImm : PortSlot → BitVec 26}
    (pc : s.pc = base + 0x1c8) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem) (status : s.readReg64 .x0 = 4)
    (access : PairContinueAccess base target s)
    (copyDisp : target .copy - (base + 0x3a4) = copyImm.signExtend 64 <<< 2)
    (loadDisp : ∀ slot : PortSlot,
      target .loadBE - (base + BitVec.ofNat 64 (4 * slot.callSite)) = (loadImm slot).signExtend 64 <<< 2) :
    ∃ t, Steps (program base target) s t ∧ PairContinueResult base s t := by
  obtain ⟨a, stores, apc, am, af, al, asp, ak, ao, an⟩ := publishPairSpan pc live loaded access.slot
  have aLoaded : (program base target).CodeLoaded a.mem := loadedAfterPairFrame loaded af access.slot.codeApart
  have finish (t : State) (path : Steps (program base target) s t)
      (pc : t.pc = base + 0x3b0) (tl : t.status = .Running) (ts : t.sp = s.sp) (tc : t.readReg64 .x0 = 4)
      (tm : t.mem = pairContinuedMemory base s) (mask : t.readReg64 .x28 = pairContinuedMask base s)
      (kept : ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 27 →
        t.readReg64 (.gpr r) = s.readReg64 (.gpr r))
      (image : (program base target).CodeLoaded t.mem)
      (rowCells : ∀ i < 8,
        t.mem.cells (pairNextValueRow s + 24#64 + BitVec.ofNat 64 i) =
          (pairSlotMemory base s).cells (pairNextValueRow s + 24#64 + BitVec.ofNat 64 i))
      (accepted : ¬ pairContinuedRejected base s) :
      ∃ out, Steps (program base target) s out ∧ PairContinueResult base s out := by
    have tx25 := kept 25#5 (by decide) (by decide)
    have tx23 := kept 23#5 (by decide) (by decide)
    have trow : pairNextValueRow t = pairNextValueRow s := by simp only [pairNextValueRow, pairNextValueIndex, tx25, tx23]
    have read : t.mem.canRead (pairNextValueRow t + 24#64) 8 = true := by
      rw [trow]; exact (canRead_same _ _ rowCells).trans access.advanceRead
    let out := pairAdvance base t
    have advance : Steps (program base target) t out := pairAdvance_steps pc tl image read
    have outReg (r : BitVec 5) (ge : 19 ≤ r.toNat) (n25 : r ≠ 25#5) (n27 : r ≠ 27#5) :
        out.readReg64 (.gpr r) = t.readReg64 (.gpr r) := by
      have n9 : r ≠ 9#5 := fun h => by rw [h] at ge; contradiction
      have n12 : r ≠ 12#5 := fun h => by rw [h] at ge; contradiction
      have n13 : r ≠ 13#5 := fun h => by rw [h] at ge; contradiction
      simp [out, pairAdvance, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
        n9, n12, n13, n25, n27]
    refine ⟨out, appendSteps path advance, ⟨?_, tm, ts, tl, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [if_neg accepted]; rfl
    · simpa (config := {decide := true}) [out, pairAdvance, Reg.x0, Reg.x9, Reg.x12, Reg.x13, Reg.x25, Reg.x27] using tc
    · exact (outReg 28#5 (by decide) (by decide) (by decide)).trans mask
    · intro r ge le n25
      have n27 : r ≠ 27#5 := fun h => by rw [h] at le; contradiction
      exact (outReg r ge n25 n27).trans (kept r ge (by omega))
    · intro _
      have val := read64_same _ rowCells
      have index : pairNextValueIndex t = pairNextValueIndex s := by simp only [pairNextValueIndex, tx25]
      have cursor : out.readReg64 .x25 = pairNextValueIndex t + t.mem.read64 (pairNextValueRow t + 24#64) := by
        simp (config := {decide := true}) [out, pairAdvance, Reg.x25]
      rw [cursor, index, trow, val]
    · intro _
      have tx27 := kept 27#5 (by decide) (by decide)
      simp (config := {decide := true}) [out, pairAdvance, Reg.x9, Reg.x12, Reg.x13, Reg.x25, Reg.x27, tx27]
  by_cases kind : s.mem.read64 (s.readReg64 .x12) = 1#64
  · let b := dispatchAddress base a
    let expected := pairDispatchState base s
    have atString : a.pc = base + 0x228 := apc.trans (congrArg (base + ·) (if_pos kind))
    have start : Steps (program base target) a b := dispatchAddress_steps atString al aLoaded
    have readB (r : BitVec 5) (n9 : r ≠ 9#5) (n10 : r ≠ 10#5) (n11 : r ≠ 11#5) (n16 : r ≠ 16#5) :
        b.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
      have ba : b.readReg64 (.gpr r) = a.readReg64 (.gpr r) := by
        simp [b, dispatchAddress, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, n10, n16]
      exact ba.trans (ak r n9 n10 n11 n16)
    have bm : b.mem = expected.mem := am
    have bsp : b.sp = expected.sp := asp
    have bOut : b.readReg64 .x21 = expected.readReg64 .x21 :=
      readB 21#5 (by decide) (by decide) (by decide) (by decide)
    have bKey : b.readReg64 .x14 = expected.readReg64 .x14 :=
      readB 14#5 (by decide) (by decide) (by decide) (by decide)
    have bKeyWidth : b.readReg64 .x15 = expected.readReg64 .x15 :=
      readB 15#5 (by decide) (by decide) (by decide) (by decide)
    have bMask : b.readReg64 .x28 = expected.readReg64 .x28 :=
      readB 28#5 (by decide) (by decide) (by decide) (by decide)
    have bValue : b.readReg64 .x10 = expected.readReg64 .x10 := by
      have src := ak 22#5 (by decide) (by decide) (by decide) (by decide)
      simp (config := {decide := true}) [b, dispatchAddress, expected, pairDispatchState, Reg.x10, Reg.x11, Reg.x16, Reg.x22,
        show a.readReg64 .x22 = s.readReg64 .x22 from src, ao]
    have bWidth : b.readReg64 .x11 = expected.readReg64 .x11 := by
      simpa (config := {decide := true}) [b, dispatchAddress, expected, pairDispatchState, Reg.x10, Reg.x11, Reg.x16] using an
    have valueAccess := restoreFieldAccess bm bsp bValue bWidth bOut (access.fieldValue kind)
    have keyRead : b.mem.canRead (b.readReg64 .x14) (b.readReg64 .x15).toNat = true := by
      rw [bm, bKey, bKeyWidth]
      exact access.fieldKey
    have code : b.readReg64 .x0 = 4 :=
      (readB 0#5 (by decide) (by decide) (by decide) (by decide)).trans status
    have keyTable : KeyTableLoaded base b.mem := bm.symm ▸ access.keyTable
    have atTable : b.readReg64 .x16 = keyTableAddress base := by
      simp [b, dispatchAddress, keyTableAddress, Reg.x16]
    obtain ⟨t, ran, result⟩ := runStringField (base := base) (target := target) (s := b)
      rfl al aLoaded code keyTable atTable keyRead valueAccess copyDisp loadDisp
    have field := fieldCase_eq bm bKey bKeyWidth bValue bWidth
    have effect := fieldMemory_eq field bm bKey bValue bWidth bOut
    have tm : t.mem = pairContinuedMemory base s := by
      rw [result.memory, effect, pairContinuedMemory, if_pos kind]
    have ts : t.sp = s.sp := result.stack.trans asp
    have mask : t.readReg64 .x28 = pairContinuedMask base s := by
      rw [result.mask, pairContinuedMask, if_pos kind]
      simp only [stringFieldMask, field, bMask, bWidth]
      rfl
    have keep (r : BitVec 5) (ge : 19 ≤ r.toNat) (le : r.toNat ≤ 27) :
        t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
      have n9 : r ≠ 9#5 := fun h => by rw [h] at ge; contradiction
      have n10 : r ≠ 10#5 := fun h => by rw [h] at ge; contradiction
      have n11 : r ≠ 11#5 := fun h => by rw [h] at ge; contradiction
      have n16 : r ≠ 16#5 := fun h => by rw [h] at ge; contradiction
      exact (result.regs r ge le).trans (readB r n9 n10 n11 n16)
    have rejected : stringFieldRejected b ↔ pairContinuedRejected base s := by
      simp only [stringFieldRejected, pairContinuedRejected, kind, true_and, field, bWidth]
      rfl
    have path := appendSteps (appendSteps stores start) ran
    by_cases ok : pairContinuedRejected base s
    · refine ⟨t, path, ⟨?_, tm, ts, result.status, result.code, mask,
        fun r ge le _ => keep r ge (by omega), fun h => (h ok).elim, fun h => (h ok).elim⟩⟩
      simpa only [if_pos (rejected.mpr ok), if_pos ok] using result.pc
    · have tp : t.pc = base + 0x3b0 := by simpa only [if_neg (fun h => ok (rejected.mp h))] using result.pc
      have frame : FieldFrame (s.readReg64 .x21) (pairSlotMemory base s) t.mem := by
        have eq : b.readReg64 .x21 = s.readReg64 .x21 := bOut
        simpa only [bm, ← result.memory, eq] using stringFieldFrame b
      have image : (program base target).CodeLoaded t.mem := by
        obtain ⟨align, extent, image⟩ := codeLoaded_iff.mp aLoaded
        refine codeLoaded_iff.mpr ⟨align, extent, ?_⟩
        intro i hi
        have no : ¬ Within (s.readReg64 .x21) 136 (base + BitVec.ofNat 64 i) := by
          rintro ⟨j, hj, atByte⟩
          exact (access.fieldValue kind).callerSeparate i hi j hj atByte
        have cell : t.mem.cells ((program base target).base + BitVec.ofNat 64 i) =
            a.mem.cells ((program base target).base + BitVec.ofNat 64 i) :=
          (frame.1 _ no).trans (congrArg (fun m : Memory => m.cells (base + BitVec.ofNat 64 i)) am.symm)
        simpa only [Memory.read8, Memory.perm, Memory.isLazyFree, cell] using image i hi
      exact finish t path tp result.status ts result.code tm mask keep image
        (fun i hi => frame.1 _ (access.advanceSeparate i hi)) ok
  · have aPC : a.pc = base + 0x3b0 := apc.trans (congrArg (base + ·) (if_neg kind))
    have no : ¬ pairContinuedRejected base s := fun h => kind h.1
    have code : a.readReg64 .x0 = 4 := (ak 0#5 (by decide) (by decide) (by decide) (by decide)).trans status
    have mask : a.readReg64 .x28 = pairContinuedMask base s := by
      rw [pairContinuedMask, if_neg kind]
      exact ak 28#5 (by decide) (by decide) (by decide) (by decide)
    have keep (r : BitVec 5) (ge : 19 ≤ r.toNat) :
        a.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
      have n9 : r ≠ 9#5 := fun h => by rw [h] at ge; contradiction
      have n10 : r ≠ 10#5 := fun h => by rw [h] at ge; contradiction
      have n11 : r ≠ 11#5 := fun h => by rw [h] at ge; contradiction
      have n16 : r ≠ 16#5 := fun h => by rw [h] at ge; contradiction
      exact ak r n9 n10 n11 n16
    apply finish a stores aPC al asp code _ mask (fun r ge _ => keep r ge) aLoaded _ no
    · rw [pairContinuedMemory, if_neg kind]
      exact am
    · intro i _
      rw [am]

end Discv5.ENRDecode.ARM64
