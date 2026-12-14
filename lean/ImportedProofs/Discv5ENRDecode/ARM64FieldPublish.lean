import ImportedProofs.Discv5ENRDecode.ARM64FieldSelect
import ImportedProofs.Discv5ENRDecode.ARM64IPv4Field
import ImportedProofs.Discv5ENRDecode.ARM64IPv6Field
import ImportedProofs.Discv5ENRDecode.ARM64PortField
import ImportedProofs.Discv5ENRDecode.ARM64SecpField

namespace Discv5.ENRDecode.ARM64
open Arm64 Image
open Discv5.Zero.ARM64 (Within)

set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

structure FieldValueAccess (base : BitVec 64) (target : Callee → BitVec 64) (s : State) : Prop where
  valueExtent : (s.readReg64 .x10).toNat + (s.readReg64 .x11).toNat ≤ 2 ^ 64
  valueReadable : s.mem.canRead (s.readReg64 .x10) (s.readReg64 .x11).toNat = true
  valueBytes : Discv5.LoadBE.ARM64.Readable s.mem (s.readReg64 .x10) (s.readReg64 .x11).toNat
  outputWritable : ∀ off n, off + n ≤ 136 →
    s.mem.canWrite (s.readReg64 .x21 + BitVec.ofNat 64 off) n = true
  presenceReadable : s.mem.canRead (s.readReg64 .x21 + 120#64) 8 = true
  callerSeparate : ∀ i < (program base target).code.length, ∀ j < 136,
    base + BitVec.ofNat 64 i ≠ s.readReg64 .x21 + BitVec.ofNat 64 j
  loadImage : Discv5.LoadBE.ARM64.ImageLoaded (target .loadBE) s.mem
  loadExtent : (target .loadBE).toNat + 32 ≤ 2 ^ 64
  stackAligned : s.sp.toNat % 16 = 0
  returnAligned : ∀ slot : PortSlot, (base + BitVec.ofNat 64 (4 * (slot.callSite + 1))).toNat % 4 = 0
  copyImage : Discv5.Copy.ARM64.ImageLoaded (target .copy) s.mem
  copyReturnSeparate : ¬ Within (target .copy) 48 (base + 0x3a8)
  copyCodeSeparate : ∀ a, Within (target .copy) 48 a → ¬ Within (s.readReg64 .x21 + 32#64) 33 a
  copyBuffersSeparate : s.readReg64 .x11 = 33#64 → ∀ a, Within (s.readReg64 .x10) 33 a → ¬ Within (s.readReg64 .x21 + 32#64) 33 a

def PortSlot.fieldCase : PortSlot → FieldCase
  | .udp4 => .udp4
  | .udp6 => .udp6

def stringFieldMemory (s : State) : Memory :=
  match fieldCase s with
  | .ipv4 => ipv4FieldMemory (s.writeReg64 .x9 ((s.mem.read16 (s.readReg64 .x14)).zeroExtend 64))
  | .ipv6 => ipv6FieldMemory s
  | .udp4 => portFieldMemory .udp4 s
  | .udp6 => portFieldMemory .udp6 s
  | .secp => secpFieldMemory s
  | _ => s.mem

def stringFieldRejected (s : State) : Prop :=
  fieldCase s = .invalidId ∨ (fieldCase s = .secp ∧ s.readReg64 .x11 ≠ 33#64)

instance (s : State) : Decidable (stringFieldRejected s) := by
  unfold stringFieldRejected
  infer_instance

def stringFieldMask (s : State) : BitVec 64 :=
  if fieldCase s = .id then s.readReg64 .x28 ||| 1
  else if fieldCase s = .secp ∧ s.readReg64 .x11 = 33#64 then s.readReg64 .x28 ||| 2
  else s.readReg64 .x28

structure StringFieldEffect (base : BitVec 64) (s t : State) : Prop where
  memory : t.mem = stringFieldMemory s
  stack : t.sp = s.sp
  status : t.status = .Running
  code : t.readReg64 .x0 = 4
  pc : t.pc = (base + if stringFieldRejected s then 0x494 else 0x3b0)
  mask : t.readReg64 .x28 = stringFieldMask s
  regs : ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 27 →
    t.readReg64 (.gpr r) = s.readReg64 (.gpr r)

theorem publishSelectedField {base : BitVec 64} {target : Callee → BitVec 64} {s a : State}
    {copyImm : BitVec 26} {loadImm : PortSlot → BitVec 26}
    (selected : FieldSelection base s a)
    (loaded : (program base target).CodeLoaded s.mem) (status : s.readReg64 .x0 = 4)
    (table : KeyTableLoaded base s.mem) (x16 : s.readReg64 .x16 = keyTableAddress base)
    (access : FieldValueAccess base target s)
    (copyDisp : target .copy - (base + 0x3a4) = copyImm.signExtend 64 <<< 2)
    (loadDisp : ∀ slot : PortSlot,
      target .loadBE - (base + BitVec.ofNat 64 (4 * slot.callSite)) = (loadImm slot).signExtend 64 <<< 2) :
    ∃ t, Steps (program base target) a t ∧ StringFieldEffect base s t := by
  have aLoaded : (program base target).CodeLoaded a.mem := selected.memory.symm ▸ loaded
  have aTable : KeyTableLoaded base a.mem := selected.memory.symm ▸ table
  have x0 : a.readReg64 .x0 = 4 := (selected.regs 0#5 (by decide) (by decide) (by decide)).trans status
  have out := selected.regs 21#5 (by decide) (by decide) (by decide)
  have ptr := selected.regs 10#5 (by decide) (by decide) (by decide)
  have width := selected.regs 11#5 (by decide) (by decide) (by decide)
  have tableReg := (selected.regs 16#5 (by decide) (by decide) (by decide)).trans x16
  have readValue {n : Nat} (widthEq : (a.readReg64 .x11).toNat = n) :
      a.mem.canRead (a.readReg64 .x10) n = true := by
    rw [← widthEq, selected.memory, ptr, width]
    exact access.valueReadable
  have writable (off n : Nat) (fit : off + n ≤ 136) :
      a.mem.canWrite (a.readReg64 .x21 + BitVec.ofNat 64 off) n = true := by
    rw [selected.memory, show a.readReg64 .x21 = s.readReg64 .x21 from out]
    exact access.outputWritable off n fit
  have readHas : a.mem.canRead (a.readReg64 .x21 + 120#64) 8 = true := by
    rw [selected.memory, show a.readReg64 .x21 = s.readReg64 .x21 from out]
    exact access.presenceReadable
  have separate (off n : Nat) (fit : off + n ≤ 136) :
      ∀ i < (program base target).code.length, ∀ j < n,
        base + BitVec.ofNat 64 i ≠ a.readReg64 .x21 + BitVec.ofNat 64 off + BitVec.ofNat 64 j := by
    intro i hi j hj
    rw [show a.readReg64 .x21 = s.readReg64 .x21 from out, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact access.callerSeparate i hi _ (by omega)
  have apart (off n : Nat) (fit : off + n ≤ 136) :
      ∀ i < (program base target).code.length,
        ¬ Within (a.readReg64 .x21 + BitVec.ofNat 64 off) n (base + BitVec.ofNat 64 i) := by
    intro i hi contains
    obtain ⟨j, hj, equal⟩ := contains
    exact separate off n fit i hi j hj equal
  have preserve (t : State)
      (h : ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 27 →
        t.readReg64 (.gpr r) = a.readReg64 (.gpr r)) :
      ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 27 →
        t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
    intro r ge le
    have n8 : r ≠ 8#5 := fun h => by rw [h] at ge; contradiction
    have n9 : r ≠ 9#5 := fun h => by rw [h] at ge; contradiction
    have n28 : r ≠ 28#5 := fun h => by rw [h] at le; contradiction
    exact (h r ge le).trans (selected.regs r n8 n9 n28)
  have port (slot : PortSlot) (caseAt : fieldCase s = slot.fieldCase) :
      ∃ t, Steps (program base target) a t ∧ StringFieldEffect base s t := by
    have atPort : a.pc = base + slot.guardPC := by
      rw [selected.pc, caseAt]
      cases slot <;> rfl
    have fit : slot.outputOffset + 8 ≤ 136 := by cases slot <;> decide
    have extent : (a.readReg64 .x10).toNat + (a.readReg64 .x11).toNat ≤ 2 ^ 64 := by
      simpa only [show a.readReg64 .x10 = s.readReg64 .x10 from ptr,
        show a.readReg64 .x11 = s.readReg64 .x11 from width] using access.valueExtent
    have reads : Discv5.LoadBE.ARM64.Readable a.mem (a.readReg64 .x10) (a.readReg64 .x11).toNat := by
      simpa only [selected.memory, show a.readReg64 .x10 = s.readReg64 .x10 from ptr,
        show a.readReg64 .x11 = s.readReg64 .x11 from width] using access.valueBytes
    obtain ⟨t, ran, tp, tl, ts, tx0, tm, keep⟩ :=
      publishPortField (base := base) (target := target) (s := a) slot atPort selected.status aLoaded x0
        (loadDisp slot) (selected.memory.symm ▸ access.loadImage) access.loadExtent extent reads
        (selected.stack.symm ▸ access.stackAligned) (access.returnAligned slot)
        (writable _ _ fit) readHas (writable 120 8 (by decide))
        (separate _ _ fit) (separate 120 8 (by decide))
    have same : portFieldMemory slot a = portFieldMemory slot s := by
      simp only [portFieldMemory, portValueValid, selected.memory,
        show a.readReg64 .x10 = s.readReg64 .x10 from ptr,
        show a.readReg64 .x11 = s.readReg64 .x11 from width,
        show a.readReg64 .x21 = s.readReg64 .x21 from out]
    have mask : t.readReg64 .x28 = a.readReg64 .x28 :=
      keep 28#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    refine ⟨t, ran, ⟨?_, ts.trans selected.stack, tl, tx0, ?_, ?_, preserve t ?_⟩⟩
    · rw [tm, same, stringFieldMemory, caseAt]
      cases slot <;> rfl
    · cases slot <;> simpa [stringFieldRejected, caseAt, PortSlot.fieldCase] using tp
    · rw [mask, selected.required, stringFieldMask, caseAt]
      cases slot <;> rfl
    · intro r ge le
      have n0 : r ≠ 0#5 := fun h => by rw [h] at ge; contradiction
      have n1 : r ≠ 1#5 := fun h => by rw [h] at ge; contradiction
      have n2 : r ≠ 2#5 := fun h => by rw [h] at ge; contradiction
      have n3 : r ≠ 3#5 := fun h => by rw [h] at ge; contradiction
      have n9 : r ≠ 9#5 := fun h => by rw [h] at ge; contradiction
      have n30 : r ≠ 30#5 := fun h => by rw [h] at le; contradiction
      exact keep r n0 n1 n2 n3 n9 n30
  cases atField : fieldCase s with
  | ignore | id | invalidId =>
    refine ⟨a, .refl _, ⟨?_, selected.stack, selected.status, x0, ?_, selected.required.trans ?_,
      preserve a (fun _ _ _ => rfl)⟩⟩
    · rw [stringFieldMemory, atField]; exact selected.memory
    · simp [selected.pc, stringFieldRejected, FieldCase.destination, atField]
    · rw [stringFieldMask, atField]; rfl
  | udp4 => exact port .udp4 atField
  | udp6 => exact port .udp6 atField
  | ipv4 =>
    obtain ⟨t, ran, tp, tl, ts, tm, keep⟩ :=
      publishIPv4Field (base := base) (target := target) (s := a)
        (by rw [selected.pc, atField]; rfl) selected.status aLoaded aTable tableReg
        (fun h => readValue (by rw [h]; decide)) (writable 80 4 (by decide))
        readHas (writable 120 8 (by decide)) (apart 80 32 (by decide)) (separate 120 8 (by decide))
    have key : a.readReg64 .x9 = _ := selected.ipv4Key atField
    have same : ipv4FieldMemory a =
        ipv4FieldMemory (s.writeReg64 .x9 ((s.mem.read16 (s.readReg64 .x14)).zeroExtend 64)) := by
      simp (config := {decide := true}) [ipv4FieldMemory, Discv5.ENRDecode.ARM64.isIPv4, key,
        State.readReg32, selected.memory, show a.readReg64 .x10 = s.readReg64 .x10 from ptr,
        show a.readReg64 .x11 = s.readReg64 .x11 from width,
        show a.readReg64 .x21 = s.readReg64 .x21 from out, Reg.x9, Reg.x10, Reg.x11, Reg.x21]
    refine ⟨t, ran, ⟨?_, ts.trans selected.stack, tl, (keep 0#5 (by decide) (by decide)).trans x0,
      ?_, ?_, preserve t ?_⟩⟩
    · rw [tm, same, stringFieldMemory, atField]
    · simpa [stringFieldRejected, atField] using tp
    · rw [show t.readReg64 .x28 = a.readReg64 .x28 from keep 28#5 (by decide) (by decide),
        selected.required, stringFieldMask, atField]
      rfl
    · intro r ge _
      have n8 : r ≠ 8#5 := fun h => by rw [h] at ge; contradiction
      have n9 : r ≠ 9#5 := fun h => by rw [h] at ge; contradiction
      exact keep r n8 n9
  | ipv6 =>
    obtain ⟨t, ran, tp, tl, ts, tm, keep⟩ :=
      publishIPv6Field (base := base) (target := target) (s := a)
        (by rw [selected.pc, atField]; rfl) selected.status aLoaded
        (fun h => readValue (by rw [h]; decide)) (writable 96 8 (by decide)) (writable 104 8 (by decide))
        readHas (writable 120 8 (by decide)) (separate 96 16 (by decide)) (separate 120 8 (by decide))
    have same : ipv6FieldMemory a = ipv6FieldMemory s := by
      simp only [ipv6FieldMemory, selected.memory, show a.readReg64 .x10 = s.readReg64 .x10 from ptr,
        show a.readReg64 .x11 = s.readReg64 .x11 from width,
        show a.readReg64 .x21 = s.readReg64 .x21 from out]
    refine ⟨t, ran, ⟨?_, ts.trans selected.stack, tl, (keep 0#5 (by decide) (by decide)).trans x0,
      ?_, ?_, preserve t ?_⟩⟩
    · rw [tm, same, stringFieldMemory, atField]
    · simpa [stringFieldRejected, atField] using tp
    · rw [show t.readReg64 .x28 = a.readReg64 .x28 from keep 28#5 (by decide) (by decide),
        selected.required, stringFieldMask, atField]
      rfl
    · intro r ge _
      have n8 : r ≠ 8#5 := fun h => by rw [h] at ge; contradiction
      have n9 : r ≠ 9#5 := fun h => by rw [h] at ge; contradiction
      exact keep r n8 n9
  | secp =>
    let e := secpCopyEntry base target (secpValueWidth base a)
    have writableKey : e.mem.canWrite (e.readReg64 .x0) 33 = true := by
      simpa (config := {decide := true}) [e, secpCopyEntry, secpValueWidth, Reg.x0, Reg.x1, Reg.x2, Reg.lr]
        using writable 32 33 (by decide)
    have keyDst : e.readReg64 .x0 = s.readReg64 .x21 + 32#64 := by
      simpa (config := {decide := true}) [e, secpCopyEntry, secpValueWidth, Reg.x0, Reg.x1, Reg.x2, Reg.lr]
        using congrArg (· + 32#64) out
    have keySrc : e.readReg64 .x1 = s.readReg64 .x10 := by
      simpa (config := {decide := true}) [e, secpCopyEntry, secpValueWidth, Reg.x1, Reg.x2, Reg.lr] using ptr
    have copy : a.readReg64 .x11 = 33#64 →
        Discv5.Copy.ARM64.Cursor (target .copy) (base + 0x3a8) e 33 := by
      intro valid
      refine ⟨⟨selected.memory.symm ▸ access.copyImage, selected.status, access.copyReturnSeparate⟩,
        ?_, writableKey, ?_, ?_, ?_⟩
      · simp (config := {decide := true}) [e, secpCopyEntry, secpValueWidth, Reg.x2, Reg.lr]
      · rw [keySrc, ← show a.readReg64 .x10 = s.readReg64 .x10 from ptr]
        exact readValue (by rw [valid]; decide)
      · rw [keyDst]; exact access.copyCodeSeparate
      · rw [keySrc, keyDst]; exact access.copyBuffersSeparate (width.symm.trans valid)
    obtain ⟨t, ran, tp, tl, ts, tx0, mask, tm, keep⟩ :=
      publishSecpField (base := base) (target := target) (s := a)
        (by rw [selected.pc, atField]; rfl) selected.status aLoaded x0 copyDisp copy (apart 32 33 (by decide))
    have same : secpFieldMemory a = secpFieldMemory s := by
      simp only [secpFieldMemory, selected.memory, show a.readReg64 .x10 = s.readReg64 .x10 from ptr,
        show a.readReg64 .x11 = s.readReg64 .x11 from width,
        show a.readReg64 .x21 = s.readReg64 .x21 from out]
    refine ⟨t, ran, ⟨?_, ts.trans selected.stack, tl, tx0, ?_, ?_, preserve t ?_⟩⟩
    · rw [tm, same, stringFieldMemory, atField]
    · rw [tp, show a.readReg64 .x11 = s.readReg64 .x11 from width]
      by_cases valid : s.readReg64 .x11 = 33#64 <;> simp [stringFieldRejected, atField, valid]
    · rw [mask, show a.readReg64 .x11 = s.readReg64 .x11 from width,
        selected.required, stringFieldMask, atField]
      by_cases valid : s.readReg64 .x11 = 33#64 <;> simp [valid]
    · intro r ge le
      have n0 : r ≠ 0#5 := fun h => by rw [h] at ge; contradiction
      have n1 : r ≠ 1#5 := fun h => by rw [h] at ge; contradiction
      have n2 : r ≠ 2#5 := fun h => by rw [h] at ge; contradiction
      have n3 : r ≠ 3#5 := fun h => by rw [h] at ge; contradiction
      have n28 : r ≠ 28#5 := fun h => by rw [h] at le; contradiction
      have n30 : r ≠ 30#5 := fun h => by rw [h] at le; contradiction
      exact keep r n0 n1 n2 n3 n28 n30

theorem runStringField {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    {copyImm : BitVec 26} {loadImm : PortSlot → BitVec 26}
    (pc : s.pc = base + 0x230) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem) (status : s.readReg64 .x0 = 4)
    (table : KeyTableLoaded base s.mem) (x16 : s.readReg64 .x16 = keyTableAddress base)
    (readKey : s.mem.canRead (s.readReg64 .x14) (s.readReg64 .x15).toNat = true)
    (access : FieldValueAccess base target s)
    (copyDisp : target .copy - (base + 0x3a4) = copyImm.signExtend 64 <<< 2)
    (loadDisp : ∀ slot : PortSlot,
      target .loadBE - (base + BitVec.ofNat 64 (4 * slot.callSite)) = (loadImm slot).signExtend 64 <<< 2) :
    ∃ t, Steps (program base target) s t ∧ StringFieldEffect base s t := by
  have idValue : s.readReg64 .x15 = 2#64 → s.mem.read16 (s.readReg64 .x14) = 0x6469#16 →
      s.readReg64 .x11 = 2#64 → s.mem.canRead (s.readReg64 .x10) 2 = true := by
    intro _ _ h
    simpa [h] using access.valueReadable
  obtain ⟨a, select, field⟩ := selectStringField pc live loaded table x16 readKey idValue
  obtain ⟨t, publish, effect⟩ := publishSelectedField field loaded status table x16 access copyDisp loadDisp
  exact ⟨t, appendSteps select publish, effect⟩

end Discv5.ENRDecode.ARM64
