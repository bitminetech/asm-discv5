import Proofs.Discv5EntrySetRISCV64ShiftPublic

namespace Discv5.EntrySet.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.CandidateFind.RISCV64 (lowProduct)
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

theorem plain_install_event (s t : Machine) (base : Address) (i : SiteIndex)
    (member : i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 66 ∨ i = 67 ∨ i = 68 ∨ i = 69 ∨ i = 70 ∨ i = 71 ∨ i = 72 ∨ i = 73 ∨ i = 74 ∨ i = 75 ∨ i = 76) :
    observation s base i = observation t base i := by
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

def keyCopyTrace (s : Machine) (base : Address) (i : Nat) : List Access :=
  [observation s base 66,observation s base 67,observation s base 68,observation s base 69] ++
  (Discv5.Copy.RISCV64.publicTrace (copyPC base) (keyLoan s).size (slotAddress s i + 8#64) (keyLoan s).base).map copyAccess

def valueCopyTrace (s : Machine) (base : Address) (i : Nat) : List Access :=
  [observation s base 70,observation s base 71,observation s base 72,observation s base 73] ++
  (Discv5.Copy.RISCV64.publicTrace (copyPC base) (valueLoan s).size (slotAddress s i + 24#64) (valueLoan s).base).map copyAccess

theorem copy_key_public {p : Placement} {initial s : Machine} {base : Address} {i : Nat}
    (entry : Entry p initial base) (checked : Equal Discv5.Copy.RISCV64.requirements)
    (cursor : Cursor p initial base 66 s) (fit : i < 16)
    (slotReg : s.regs.get? .x24 = some (slotAddress initial i))
    (keyReg : s.regs.get? .x18 = some (keyLoan initial).base)
    (sizeReg : s.regs.get? .x19 = some (BitVec.ofNat 64 (keyLoan initial).size)) :
    ∃ trace t, Replay base (link initial) s trace t ∧ Cursor p initial base 70 t ∧
      (∀ k < (keyLoan initial).size,
        (view p t).byteAt (slotAddress initial i + 8#64 + BitVec.ofNat 64 k) =
          (view p s).byteAt ((keyLoan initial).base + BitVec.ofNat 64 k)) ∧
      (∀ a, ¬(⟨slotAddress initial i + 8#64,(keyLoan initial).size⟩ : Region).Contains a →
        (Readable initial a ∨ Writable initial a) → t.mem[(p.physical a).toNat]? = s.mem[(p.physical a).toNat]?) ∧
      (∀ r, Discv5.Copy.RISCV64.WritableRegister r = false → r ≠ .PC → r ≠ .nextPC → r ≠ .x1 →
        t.regs.get? r = s.regs.get? r) ∧ trace.length = 7*(keyLoan initial).size + 6 ∧ trace = keyCopyTrace initial base i := by
  have keyBound : (keyLoan initial).size ≤ 16 := by simpa [keyCapacity] using entry.keySize.2
  have slice := slot_slice entry (i := i) (off := 8) (n := (keyLoan initial).size) fit (by decide) (by omega)
  have sourceFit : (keyLoan initial).Valid := entry.readValid _ (by simp [readRegions])
  have apart : (keyLoan initial).Disjoint ⟨slotAddress initial i + 8#64,(keyLoan initial).size⟩ := by
    intro a src dst
    exact entry.tableApart (keyLoan initial) (by simp) a (slot_in_table entry fit a (slice.2 a dst)) src
  obtain ⟨a,ca⟩ := cursor.addAt (j := (67 : SiteIndex)) entry .x10 .x24 (slotAddress initial i) 8
    (by simpa [prepared,Gpr.read,read_put_other] using slotReg) rfl rfl
  obtain ⟨b,cb⟩ := ca.moveAt (j := (68 : SiteIndex)) entry .x11 .x18 (keyLoan initial).base
    (by simpa [prepared,Gpr.read,Gpr.write,writeAdvance,read_put_other] using keyReg) rfl rfl
  obtain ⟨c,cc⟩ := cb.moveAt (j := (69 : SiteIndex)) entry .x12 .x19 (BitVec.ofNat 64 (keyLoan initial).size)
    (by simpa [prepared,Gpr.read,Gpr.write,writeAdvance,read_put_other] using sizeReg) rfl rfl
  let t67 := writeAdvance base 66 s .x10 (slotAddress initial i + (8#12).signExtend 64) (sitePC base 67)
  let t68 := writeAdvance base 67 t67 .x11 (keyLoan initial).base (sitePC base 68)
  let t69 := writeAdvance base 68 t68 .x12 (BitVec.ofNat 64 (keyLoan initial).size) (sitePC base 69)
  have dstReg : t69.regs.get? .x10 = some (slotAddress initial i + 8#64) := by
    simp [t69,t68,t67,prepared,Gpr.write,writeAdvance,read_put_other,read_put]
  have srcReg : t69.regs.get? .x11 = some (keyLoan initial).base := by
    simp [t69,t68,prepared,Gpr.write,writeAdvance,read_put_other,read_put]
  have lenReg : t69.regs.get? .x12 = some (BitVec.ofNat 64 (keyLoan initial).size) := by
    simp [t69,prepared,Gpr.write,writeAdvance,read_put_other,read_put]
  obtain ⟨call,t,run,next,effect,callLength,callShape⟩ := cc.invokeCopy_public (j := (70 : SiteIndex)) entry checked
    (by simp [callOffsets] : 202 ∈ callOffsets) rfl (-4666) rfl rfl rfl rfl dstReg srcReg lenReg
    (by omega) sourceFit slice.1 apart
    (fun _ own => ⟨keyLoan initial,by simp [readRegions],own⟩)
    (fun _ own => slot_writable entry fit (slice.2 _ own))
  refine ⟨_,t,((a.append b).append c).append run,next,?_,?_,?_,?_,?_⟩
  · intro k hk
    simpa [view,enterCopy,t69,t68,t67,prepared,Gpr.write,writeAdvance] using effect.writes k hk
  · intro addr away allowed
    simpa [enterCopy,t69,t68,t67,prepared,Gpr.write,writeAdvance] using effect.outside addr away allowed
  · intro r stays pc next x1
    rw [effect.registers r stays]
    have x10 : r ≠ .x10 := by intro eq; subst r; contradiction
    have x11 : r ≠ .x11 := by intro eq; subst r; contradiction
    have x12 : r ≠ .x12 := by intro eq; subst r; contradiction
    simp [enterCopy,t69,t68,t67,prepared,Gpr.write,writeAdvance,read_put_other,pc,next,x1,x10,x11,x12]
  · simp [List.length_append,callLength]
  · simp only [keyCopyTrace,callShape,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append]
    congr 1 <;> first
      | exact plain_install_event _ _ base 66 (by decide)
      | exact plain_install_event _ _ base 67 (by decide)
      | exact plain_install_event _ _ base 68 (by decide)
      | exact plain_install_event _ _ base 69 (by decide)


/-- Execute the actual value-copy JAL using the checked linked copy contract. -/
theorem copy_value_public {p : Placement} {initial s : Machine} {base : Address} {i : Nat}
    (entry : Entry p initial base) (checked : Equal Discv5.Copy.RISCV64.requirements)
    (cursor : Cursor p initial base 70 s) (fit : i < 16)
    (slotReg : s.regs.get? .x24 = some (slotAddress initial i))
    (valueReg : s.regs.get? .x20 = some (valueLoan initial).base)
    (sizeReg : s.regs.get? .x21 = some (BitVec.ofNat 64 (valueLoan initial).size)) :
    ∃ trace t, Replay base (link initial) s trace t ∧ Cursor p initial base 74 t ∧
      (∀ k < (valueLoan initial).size,
        (view p t).byteAt (slotAddress initial i + 24#64 + BitVec.ofNat 64 k) =
          (view p s).byteAt ((valueLoan initial).base + BitVec.ofNat 64 k)) ∧
      (∀ a, ¬(⟨slotAddress initial i + 24#64,(valueLoan initial).size⟩ : Region).Contains a →
        (Readable initial a ∨ Writable initial a) → t.mem[(p.physical a).toNat]? = s.mem[(p.physical a).toNat]?) ∧
      (∀ r, Discv5.Copy.RISCV64.WritableRegister r = false → r ≠ .PC → r ≠ .nextPC → r ≠ .x1 →
        t.regs.get? r = s.regs.get? r) ∧ trace.length = 7*(valueLoan initial).size + 6 ∧ trace = valueCopyTrace initial base i := by
  have valueBound : (valueLoan initial).size ≤ 64 := by simpa [valueCapacity] using entry.valueSize
  have slice := slot_slice entry (i := i) (off := 24) (n := (valueLoan initial).size) fit (by decide) (by omega)
  have sourceFit : (valueLoan initial).Valid := entry.readValid _ (by simp [readRegions])
  have apart : (valueLoan initial).Disjoint ⟨slotAddress initial i + 24#64,(valueLoan initial).size⟩ := by
    intro a src dst
    exact entry.tableApart (valueLoan initial) (by simp) a (slot_in_table entry fit a (slice.2 a dst)) src
  obtain ⟨a,ca⟩ := cursor.addAt (j := (71 : SiteIndex)) entry .x10 .x24 (slotAddress initial i) 24
    (by simpa [prepared,Gpr.read,read_put_other] using slotReg) rfl rfl
  obtain ⟨b,cb⟩ := ca.moveAt (j := (72 : SiteIndex)) entry .x11 .x20 (valueLoan initial).base
    (by simpa [prepared,Gpr.read,Gpr.write,writeAdvance,read_put_other] using valueReg) rfl rfl
  obtain ⟨c,cc⟩ := cb.moveAt (j := (73 : SiteIndex)) entry .x12 .x21 (BitVec.ofNat 64 (valueLoan initial).size)
    (by simpa [prepared,Gpr.read,Gpr.write,writeAdvance,read_put_other] using sizeReg) rfl rfl
  let t71 := writeAdvance base 70 s .x10 (slotAddress initial i + (24#12).signExtend 64) (sitePC base 71)
  let t72 := writeAdvance base 71 t71 .x11 (valueLoan initial).base (sitePC base 72)
  let t73 := writeAdvance base 72 t72 .x12 (BitVec.ofNat 64 (valueLoan initial).size) (sitePC base 73)
  have dstReg : t73.regs.get? .x10 = some (slotAddress initial i + 24#64) := by
    simp [t73,t72,t71,prepared,Gpr.write,writeAdvance,read_put_other,read_put]
  have srcReg : t73.regs.get? .x11 = some (valueLoan initial).base := by
    simp [t73,t72,prepared,Gpr.write,writeAdvance,read_put_other,read_put]
  have lenReg : t73.regs.get? .x12 = some (BitVec.ofNat 64 (valueLoan initial).size) := by
    simp [t73,prepared,Gpr.write,writeAdvance,read_put_other,read_put]
  obtain ⟨call,t,run,next,effect,callLength,callShape⟩ := cc.invokeCopy_public (j := (74 : SiteIndex)) entry checked
    (by simp [callOffsets] : 214 ∈ callOffsets) rfl (-4678) rfl rfl rfl rfl dstReg srcReg lenReg
    (by omega) sourceFit slice.1 apart
    (fun _ own => ⟨valueLoan initial,by simp [readRegions],own⟩)
    (fun _ own => slot_writable entry fit (slice.2 _ own))
  refine ⟨_,t,((a.append b).append c).append run,next,?_,?_,?_,?_,?_⟩
  · intro k hk
    simpa [view,enterCopy,t73,t72,t71,prepared,Gpr.write,writeAdvance] using effect.writes k hk
  · intro addr away allowed
    simpa [enterCopy,t73,t72,t71,prepared,Gpr.write,writeAdvance] using effect.outside addr away allowed
  · intro r stays pc next x1
    rw [effect.registers r stays]
    have x10 : r ≠ .x10 := by intro eq; subst r; contradiction
    have x11 : r ≠ .x11 := by intro eq; subst r; contradiction
    have x12 : r ≠ .x12 := by intro eq; subst r; contradiction
    simp [enterCopy,t73,t72,t71,prepared,Gpr.write,writeAdvance,read_put_other,pc,next,x1,x10,x11,x12]
  · simp [List.length_append,callLength]
  · simp only [valueCopyTrace,callShape,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append]
    congr 1 <;> first
      | exact plain_install_event _ _ base 70 (by decide)
      | exact plain_install_event _ _ base 71 (by decide)
      | exact plain_install_event _ _ base 72 (by decide)
      | exact plain_install_event _ _ base 73 (by decide)


theorem payloads_ready_public {p : Placement} {initial s : Machine} {base : Address} {i : Nat}
    (entry : Entry p initial base) (checked : Equal Discv5.Copy.RISCV64.requirements)
    (start : PayloadRegisters p initial base i 66 s) (fit : i < 16) :
    ∃ trace mid t, Replay base (link initial) s trace t ∧ Cursor p initial base 74 t ∧ SpillIntact p initial t ∧
      (∀ k < (keyLoan initial).size, (view p mid).byteAt (slotAddress initial i + 8#64 + BitVec.ofNat 64 k) =
        (view p s).byteAt ((keyLoan initial).base + BitVec.ofNat 64 k)) ∧
      (∀ k < (valueLoan initial).size, (view p t).byteAt (slotAddress initial i + 24#64 + BitVec.ofNat 64 k) =
        (view p mid).byteAt ((valueLoan initial).base + BitVec.ofNat 64 k)) ∧
      (∀ a, ¬(⟨slotAddress initial i + 8#64,(keyLoan initial).size⟩ : Region).Contains a →
        (Readable initial a ∨ Writable initial a) → mid.mem[(p.physical a).toNat]? = s.mem[(p.physical a).toNat]?) ∧
      (∀ a, ¬(⟨slotAddress initial i + 24#64,(valueLoan initial).size⟩ : Region).Contains a →
        (Readable initial a ∨ Writable initial a) → t.mem[(p.physical a).toNat]? = mid.mem[(p.physical a).toNat]?) ∧
      trace.length = 7*((keyLoan initial).size+(valueLoan initial).size)+12 ∧ trace = keyCopyTrace initial base i ++ valueCopyTrace initial base i := by
  obtain ⟨head,mid,run,at70,keyWrite,keyFrame,keyRegs,headLength,headShape⟩ :=
    copy_key_public entry checked start.cursor fit start.slot start.key start.keySize
  have slot : mid.regs.get? .x24 = some (slotAddress initial i) :=
    (keyRegs .x24 rfl (by decide) (by decide) (by decide)).trans start.slot
  have value : mid.regs.get? .x20 = some (valueLoan initial).base :=
    (keyRegs .x20 rfl (by decide) (by decide) (by decide)).trans start.value
  have valueSize : mid.regs.get? .x21 = some (BitVec.ofNat 64 (valueLoan initial).size) :=
    (keyRegs .x21 rfl (by decide) (by decide) (by decide)).trans start.valueSize
  have keyBound : (keyLoan initial).size ≤ 16 := by simpa [keyCapacity] using entry.keySize.2
  have valueBound : (valueLoan initial).size ≤ 64 := by simpa [valueCapacity] using entry.valueSize
  have keySlice := slot_slice entry (i := i) (off := 8) (n := (keyLoan initial).size) fit (by decide) (by omega)
  have valueSlice := slot_slice entry (i := i) (off := 24) (n := (valueLoan initial).size) fit (by decide) (by omega)
  have midSpills := start.spills.afterTableWrite entry (fun a hit => slot_in_table entry fit a (keySlice.2 a hit)) keyFrame
  obtain ⟨tail,t,path,at74,valueWrite,valueFrame,valueRegs,tailLength,tailShape⟩ :=
    copy_value_public entry checked at70 fit slot value valueSize
  have finalSpills := midSpills.afterTableWrite entry (fun a hit => slot_in_table entry fit a (valueSlice.2 a hit)) valueFrame
  refine ⟨_,mid,t,run.append path,at74,finalSpills,keyWrite,valueWrite,keyFrame,valueFrame,?_,by rw [headShape,tailShape]⟩
  simp only [List.length_append,headLength,tailLength]
  omega



private theorem scale_product (i : Nat) (bound : i < 16) :
    mult_to_bits_half lowProduct.signed_rs1 lowProduct.signed_rs2 (BitVec.ofNat 64 i) 96#64 lowProduct.result_part =
      BitVec.ofNat 64 (i * 96) := by
  have finite : ∀ j : Fin 16,
      mult_to_bits_half lowProduct.signed_rs1 lowProduct.signed_rs2 (BitVec.ofNat 64 j.val)
        96#64 lowProduct.result_part = BitVec.ofNat 64 (j.val * 96) := by decide +kernel
  exact finite ⟨i, bound⟩

def prepareTrace (s : Machine) (base : Address) : List Access :=
  [observation s base 60,observation s base 61,observation s base 62,observation s base 63]

def lengthStoresTrace (s : Machine) (base : Address) (i : Nat) : List Access :=
  [⟨sitePC base 64, Discv5.LogDistance.RISCV64.granulesAt (sitePC base 64) (siteAt 64).encoding,
    none, some (slotAddress s i, 1)⟩,
   ⟨sitePC base 65, Discv5.LogDistance.RISCV64.granulesAt (sitePC base 65) (siteAt 65).encoding,
    none, some (slotAddress s i + 1#64, 1)⟩]

theorem prepare_update_public {p : Placement} {initial s : Machine} {base : Address} {i : Nat}
    (entry : Entry p initial base) (start : UpdateRegisters p initial base i s) (fit : i < 16) :
    ∃ trace t, Replay base (link initial) s trace t ∧ Cursor p initial base 64 t ∧
      t.mem = s.mem ∧ t.regs.get? .x24 = some (slotAddress initial i) ∧
      (∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x5 → r ≠ .x24 → t.regs.get? r = s.regs.get? r) ∧
      trace.length = 4 ∧ trace = prepareTrace initial base := by
  obtain ⟨a,ca⟩ := start.cursor.addAt (j := (61 : SiteIndex)) entry .x5 .zero 0 96 rfl rfl rfl
  obtain ⟨b,cb⟩ := ca.multiplyAt (j := (62 : SiteIndex)) entry .x5 .x22 .x5 (BitVec.ofNat 64 i) 96
    (by simpa [prepared,Gpr.read,Gpr.write,writeAdvance,read_put_other] using start.index)
    (by simp [prepared,Gpr.read,Gpr.write,writeAdvance,read_put_other,read_put]) rfl rfl
  obtain ⟨c,cc⟩ := cb.addAt (j := (63 : SiteIndex)) entry .x24 .x9 (stateAddress initial) 504
    (by simpa [prepared,Gpr.read,Gpr.write,writeAdvance,read_put_other] using start.state) rfl rfl
  obtain ⟨d,cd⟩ := cc.sumAt (j := (64 : SiteIndex)) entry .x24 .x24 .x5
    (stateAddress initial + 504#64) (BitVec.ofNat 64 (i*96))
    (by simp [prepared,Gpr.read,Gpr.write,writeAdvance,read_put_other,read_put])
    (by simp [prepared,Gpr.read,Gpr.write,writeAdvance,read_put_other,read_put,scale_product i fit]) rfl rfl
  refine ⟨_,_,((a.append b).append c).append d,cd,rfl,?_,?_,rfl,?_⟩
  · simp [writeAdvance,prepared,Gpr.write,read_put_other,read_put,slotAddress,tableAddress,entriesOffset,slotSize,Nat.mul_comm]
  · intro r pc next x5 x24
    simp [writeAdvance,prepared,Gpr.write,read_put_other,pc,next,x5,x24]
  · simp only [prepareTrace,List.append_assoc,List.cons_append,List.nil_append,List.singleton_append]
    congr 1 <;> first
      | exact plain_install_event _ _ base 60 (by decide)
      | exact plain_install_event _ _ base 61 (by decide)
      | exact plain_install_event _ _ base 62 (by decide)
      | exact plain_install_event _ _ base 63 (by decide)

/-- The two native byte stores install the key and value lengths in the selected slot. -/
theorem write_lengths_public {p : Placement} {initial s : Machine} {base : Address} {i : Nat}
    (entry : Entry p initial base) (cursor : Cursor p initial base 64 s) (fit : i < 16)
    (slotReg : s.regs.get? .x24 = some (slotAddress initial i))
    (keyReg : s.regs.get? .x19 = some (BitVec.ofNat 64 (keyLoan initial).size))
    (valueReg : s.regs.get? .x21 = some (BitVec.ofNat 64 (valueLoan initial).size)) :
    let first := put (Discv5.StoreBE.RISCV64.patchRAM (prepared base 64 s)
      (p.physical (slotAddress initial i)) (BitVec.ofNat 8 (keyLoan initial).size)) .PC (sitePC base 65)
    let last := put (Discv5.StoreBE.RISCV64.patchRAM (prepared base 65 first)
      (p.physical (slotAddress initial i + 1#64)) (BitVec.ofNat 8 (valueLoan initial).size)) .PC (sitePC base 66)
    ∃ trace, Replay base (link initial) s trace last ∧ Cursor p initial base 66 last ∧ trace.length = 2 ∧ trace = lengthStoresTrace initial base i := by
  have at0 : Writable initial (slotAddress initial i + (0#12).signExtend 64) := by
    apply slot_writable entry fit
    simpa using offset_in_region (slot_valid entry fit) (i := 0) (by decide : 0 < 96)
  have at1 : Writable initial (slotAddress initial i + (1#12).signExtend 64) := by
    apply slot_writable entry fit
    simpa using offset_in_region (slot_valid entry fit) (i := 1) (by decide : 1 < 96)
  obtain ⟨a,ca⟩ := cursor.storeByteAt (j := (65 : SiteIndex)) entry .x19 .x24
    (slotAddress initial i) (BitVec.ofNat 64 (keyLoan initial).size) 0
    (by simpa [prepared,Gpr.read,read_put_other] using slotReg)
    (by simpa [prepared,Gpr.read,read_put_other] using keyReg) at0 rfl rfl
  obtain ⟨b,cb⟩ := ca.storeByteAt (j := (66 : SiteIndex)) entry .x21 .x24
    (slotAddress initial i) (BitVec.ofNat 64 (valueLoan initial).size) 1
    (by simpa [prepared,Gpr.read,read_put_other,Discv5.StoreBE.RISCV64.patchRAM] using slotReg)
    (by simpa [prepared,Gpr.read,read_put_other,Discv5.StoreBE.RISCV64.patchRAM] using valueReg) at1 rfl rfl
  let firstRaw := put (Discv5.StoreBE.RISCV64.patchRAM (prepared base 64 s)
    (p.physical (slotAddress initial i + (0#12).signExtend 64))
    ((BitVec.ofNat 64 (keyLoan initial).size).setWidth 8)) .PC (sitePC base 65)
  refine ⟨[observation s base 64,observation firstRaw base 65],?_,?_,rfl,?_⟩
  · simpa using a.append b
  · simpa using cb

  · have firstEq : observation s base 64 =
        ⟨sitePC base 64, Discv5.LogDistance.RISCV64.granulesAt (sitePC base 64) (siteAt 64).encoding,
          none, some (slotAddress initial i, 1)⟩ := by
      change Access.mk _ _ none (some (((s.regs.get? .x24).getD 0) + (0#12).signExtend 64, 1)) = _
      simp [slotReg]
    have secondEq : observation firstRaw base 65 =
        ⟨sitePC base 65, Discv5.LogDistance.RISCV64.granulesAt (sitePC base 65) (siteAt 65).encoding,
          none, some (slotAddress initial i + 1#64, 1)⟩ := by
      change Access.mk _ _ none (some (((firstRaw.regs.get? .x24).getD 0) + (1#12).signExtend 64, 1)) = _
      simp [firstRaw,prepared,Discv5.StoreBE.RISCV64.patchRAM,read_put_other,slotReg]
    simp [lengthStoresTrace,firstEq,secondEq]


theorem lengths_ready_public {p : Placement} {initial s : Machine} {base : Address} {i : Nat}
    (entry : Entry p initial base) (start : UpdateRegisters p initial base i s) (fit : i < 16) :
    ∃ trace t, Replay base (link initial) s trace t ∧ PayloadRegisters p initial base i 66 t ∧
      t.mem = (Discv5.StoreBE.RISCV64.patchRAM
        (Discv5.StoreBE.RISCV64.patchRAM s (p.physical (slotAddress initial i)) (BitVec.ofNat 8 (keyLoan initial).size))
        (p.physical (slotAddress initial i + 1#64)) (BitVec.ofNat 8 (valueLoan initial).size)).mem ∧ trace.length = 6 ∧ trace = prepareTrace initial base ++ lengthStoresTrace initial base i := by
  obtain ⟨head,u,prepare,at64,mem,slot,keeps,headLength,headShape⟩ := prepare_update_public entry start fit
  have key : u.regs.get? .x19 = some (BitVec.ofNat 64 (keyLoan initial).size) := by
    rw [keeps .x19 (by decide) (by decide) (by decide) (by decide)]
    exact start.keySize
  have value : u.regs.get? .x21 = some (BitVec.ofNat 64 (valueLoan initial).size) := by
    rw [keeps .x21 (by decide) (by decide) (by decide) (by decide)]
    exact start.valueSize
  obtain ⟨tail,stores,at66,tailLength,tailShape⟩ := write_lengths_public entry at64 fit slot key value
  let first := put (Discv5.StoreBE.RISCV64.patchRAM (prepared base 64 u)
    (p.physical (slotAddress initial i)) (BitVec.ofNat 8 (keyLoan initial).size)) .PC (sitePC base 65)
  let last := put (Discv5.StoreBE.RISCV64.patchRAM (prepared base 65 first)
    (p.physical (slotAddress initial i + 1#64)) (BitVec.ofNat 8 (valueLoan initial).size)) .PC (sitePC base 66)
  have firstInside : (table initial).Contains (slotAddress initial i) :=
    slot_in_table entry fit _ (by simpa using offset_in_region (slot_valid entry fit) (i := 0) (by decide : 0 < 96))
  have secondInside : (table initial).Contains (slotAddress initial i + 1#64) :=
    slot_in_table entry fit _ (by simpa using offset_in_region (slot_valid entry fit) (i := 1) (by decide : 1 < 96))
  have spillU : SpillIntact p initial u := start.spills.same mem
  have spillFirst : SpillIntact p initial first := ((spillU.same rfl).patchTableByte entry firstInside _).same rfl
  have spillLast : SpillIntact p initial last := ((spillFirst.same rfl).patchTableByte entry secondInside _).same rfl
  refine ⟨_,last,prepare.append stores,⟨at66,spillLast,?_,?_,?_,?_,?_⟩,?_,?_,by rw [headShape,tailShape]⟩
  all_goals try simp [last,first,prepared,Discv5.StoreBE.RISCV64.patchRAM,read_put_other,slot,key,value,
    keeps,start.key,start.keySize,start.value,start.valueSize]
  · change (u.mem.insert _ _).insert _ _ = (s.mem.insert _ _).insert _ _
    rw [mem]
  · simp [List.length_append,headLength,tailLength]



theorem installation_trace_public {p q : Placement} {s t : Machine} {base : Address} {i : Nat}
    (pub : SamePublic p q s t) :
    (prepareTrace s base ++ lengthStoresTrace s base i) ++ (keyCopyTrace s base i ++ valueCopyTrace s base i) =
    (prepareTrace t base ++ lengthStoresTrace t base i) ++ (keyCopyTrace t base i ++ valueCopyTrace t base i) := by
  have slot : slotAddress s i = slotAddress t i := by simp [slotAddress,tableAddress,pub.state]
  unfold prepareTrace lengthStoresTrace keyCopyTrace valueCopyTrace
  rw [slot,pub.keyLoan,pub.valueLoan]
  repeat first
    | rw [plain_install_event s t base 60 (by decide)]
    | rw [plain_install_event s t base 61 (by decide)]
    | rw [plain_install_event s t base 62 (by decide)]
    | rw [plain_install_event s t base 63 (by decide)]
    | rw [plain_install_event s t base 66 (by decide)]
    | rw [plain_install_event s t base 67 (by decide)]
    | rw [plain_install_event s t base 68 (by decide)]
    | rw [plain_install_event s t base 69 (by decide)]
    | rw [plain_install_event s t base 70 (by decide)]
    | rw [plain_install_event s t base 71 (by decide)]
    | rw [plain_install_event s t base 72 (by decide)]
    | rw [plain_install_event s t base 73 (by decide)]

end Discv5.EntrySet.RISCV64
