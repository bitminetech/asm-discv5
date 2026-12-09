import Proofs.Discv5EntrySetRISCV64CompareCount
import Proofs.Discv5EntrySetRISCV64PublicTrace

namespace Discv5.EntrySet.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

theorem plain_compare_event (s t : Machine) (base : Address) (i : SiteIndex)
    (member : i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 33 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41) :
    observation s base i = observation t base i := by
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem public_compare_within {p : Placement} {initial s : Machine} {base : Address} {i j : Nat}
    (entry : Entry p initial base) (head : CompareHead p initial base i j s)
    (insideSlot : j < ((view p initial).byteAt (slotAddress initial i)).toNat)
    (insideKey : j < (keyLoan initial).size) :
    ∃ trace t, Replay base (link initial) s trace t ∧ trace.length = 2 ∧ trace = [observation initial base 29,observation initial base 30] ∧ Cursor p initial base 31 t ∧
      t.regs.get? .x28 = some (slotAddress initial i + 8#64) ∧
      t.regs.get? .x18 = some (keyLoan initial).base ∧
      t.regs.get? .x29 = some (BitVec.ofNat 64 j) ∧
      (∀ r, r ≠ .PC → r ≠ .nextPC → t.regs.get? r = s.regs.get? r) ∧
      t.mem = (spillMemory p initial 13).mem ∧
      (∀ a, Readable initial a → ¬(stack initial).Contains a →
        (view p t).byteAt a = (view p initial).byteAt a) := by
  have small : j < 2^64 := by have h := entry.keySize.2; simp [keyCapacity] at h; omega
  have first : decide ((((view p initial).byteAt (slotAddress initial i)).zeroExtend 64).toNat ≤
      (BitVec.ofNat 64 j).toNat) = false := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)] at insideSlot ⊢
    omega
  obtain ⟨a,ca⟩ := head.cursor.orderAt (j := (30 : SiteIndex)) entry .x29 .x7
    (BitVec.ofNat 64 j) (((view p initial).byteAt (slotAddress initial i)).zeroExtend 64) false false 36
    (by simpa [prepared,Gpr.read,read_put_other] using head.offset)
    (by simpa [prepared,Gpr.read,read_put_other] using head.slotLength) rfl first rfl
  have keyFit : (keyLoan initial).size < 2^64 := by have h := entry.keySize.2; simp [keyCapacity] at h; omega
  have second : decide ((BitVec.ofNat 64 (keyLoan initial).size).toNat ≤ (BitVec.ofNat 64 j).toNat) = false := by
    simp [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt keyFit,insideKey]
  obtain ⟨b,cb⟩ := ca.orderAt (j := (31 : SiteIndex)) entry .x29 .x19 (BitVec.ofNat 64 j)
    (BitVec.ofNat 64 (keyLoan initial).size) false false 48
    (by simpa [prepared,jumpTo,Gpr.read,read_put_other] using head.offset)
    (by simpa [prepared,jumpTo,Gpr.read,read_put_other] using head.keySize) rfl second rfl
  refine ⟨_,_,a.append b,by rfl,by congr 1 <;> first | exact plain_compare_event _ _ base 29 (by decide) | exact plain_compare_event _ _ base 30 (by decide),cb,?_,?_,?_,?_,?_,?_⟩
  all_goals try simp [jumpTo,read_put_other,head.slotKey,head.key,head.offset]
  · intro r pc next
    simp [jumpTo,read_put_other,pc,next]
  · exact head.memory
  · intro addr readable away
    exact head.unchanged addr readable away



def comparePairTrace (s : Machine) (base : Address) (i j : Nat) : List Access :=
  [observation s base 29,observation s base 30,observation s base 31,
   ⟨sitePC base 32, Discv5.LogDistance.RISCV64.granulesAt (sitePC base 32) (siteAt 32).encoding,
    some (slotAddress s i + 8#64 + BitVec.ofNat 64 j, 1), none⟩,
   observation s base 33,
   ⟨sitePC base 34, Discv5.LogDistance.RISCV64.granulesAt (sitePC base 34) (siteAt 34).encoding,
    some ((keyLoan s).base + BitVec.ofNat 64 j, 1), none⟩]

theorem public_compare_load_pair {p : Placement} {initial s : Machine} {base : Address} {i j : Nat}
    (entry : Entry p initial base) (head : CompareHead p initial base i j s)
    (indexBound : i < 16)
    (insideSlot : j < ((view p initial).byteAt (slotAddress initial i)).toNat)
    (insideKey : j < (keyLoan initial).size) :
    ∃ trace t, Replay base (link initial) s trace t ∧ trace.length = 6 ∧ trace = comparePairTrace initial base i j ∧ Cursor p initial base 35 t ∧
      t.regs.get? .x30 = some (((view p initial).byteAt (slotAddress initial i + 8#64 + BitVec.ofNat 64 j)).zeroExtend 64) ∧
      t.regs.get? .x31 = some (((view p initial).byteAt ((keyLoan initial).base + BitVec.ofNat 64 j)).zeroExtend 64) ∧
      (∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x30 → r ≠ .x31 → t.regs.get? r = s.regs.get? r) ∧
      t.mem = (spillMemory p initial 13).mem ∧
      (∀ a, Readable initial a → ¬(stack initial).Contains a →
        (view p t).byteAt a = (view p initial).byteAt a) := by
  obtain ⟨trace,u,run,len,shape,c,r28,r18,r29,regs,memory,preserved⟩ := public_compare_within entry head insideSlot insideKey
  have jBound : j < 16 := by have h := entry.keySize.2; simp [keyCapacity] at h; omega
  let slotByte := slotAddress initial i + 8#64 + BitVec.ofNat 64 j
  let keyByte := (keyLoan initial).base + BitVec.ofNat 64 j
  have slotIn : (table initial).Contains slotByte := by
    have v := slot_offset_inside entry indexBound (off := 8+j) (by omega)
    simpa [slotByte, BitVec.ofNat_add, BitVec.add_assoc] using v
  have keyIn : (keyLoan initial).Contains keyByte := by
    have valid := entry.readValid (keyLoan initial) (by simp [readRegions])
    exact offset_in_region valid insideKey
  have slotRead : Readable initial slotByte := ⟨table initial, by simp [readRegions], slotIn⟩
  have keyRead : Readable initial keyByte := ⟨keyLoan initial, by simp [readRegions], keyIn⟩
  have slotAway : ¬(stack initial).Contains slotByte := by
    intro hit
    exact entry.stackApart (table initial) (by simp) _ hit slotIn
  have keyAway : ¬(stack initial).Contains keyByte := by
    intro hit
    exact entry.stackApart (keyLoan initial) (by simp) _ hit keyIn
  have slotSame := preserved slotByte slotRead slotAway
  have keySame := preserved keyByte keyRead keyAway
  obtain ⟨a,ca⟩ := c.sumAt (j := (32 : SiteIndex)) entry .x30 .x28 .x29
    (slotAddress initial i + 8#64) (BitVec.ofNat 64 j)
    (by simpa [prepared,Gpr.read,read_put_other] using r28)
    (by simpa [prepared,Gpr.read,read_put_other] using r29) rfl rfl
  obtain ⟨b,cb⟩ := ca.byteAt (j := (33 : SiteIndex)) entry .x30 .x30 slotByte 0
    (by simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put,slotByte])
    (by simpa using slotRead) rfl rfl
  obtain ⟨d,cd⟩ := cb.sumAt (j := (34 : SiteIndex)) entry .x31 .x18 .x29
    (keyLoan initial).base (BitVec.ofNat 64 j)
    (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using r18)
    (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using r29) rfl rfl
  obtain ⟨e,ce⟩ := cd.byteAt (j := (35 : SiteIndex)) entry .x31 .x31 keyByte 0
    (by simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put,keyByte])
    (by simpa using keyRead) rfl rfl
  refine ⟨_,_,(((run.append a).append b).append d).append e,by simpa [List.length_append,len],?_,ce,?_,?_,?_,?_,?_⟩
  · rw [shape]
    simp only [comparePairTrace,List.append_assoc,List.cons_append,List.nil_append,List.singleton_append]
    congr 1 <;> first
      | exact plain_compare_event _ _ base 31 (by decide)
      | exact plain_compare_event _ _ base 33 (by decide)
      | simp [observation,observe,baseRegister,prepared,writeAdvance,Gpr.write,read_put_other,read_put,r28,r18,r29,slotByte,keyByte,
          show (siteAt 31).scalar = .RTYPE (.Regidx 29,.Regidx 28,.Regidx 30,.ADD) from rfl,
          show (siteAt 33).scalar = .RTYPE (.Regidx 29,.Regidx 18,.Regidx 31,.ADD) from rfl,
          show (siteAt 32).scalar = .LOAD (0,.Regidx 30,.Regidx 30,true,1) from rfl,
          show (siteAt 34).scalar = .LOAD (0,.Regidx 31,.Regidx 31,true,1) from rfl]
  · simp [prepared,writeAdvance,Gpr.write,read_put_other,read_put,slotByte]
    exact congrArg (fun v => v.zeroExtend 64) slotSame
  · simp [prepared,writeAdvance,Gpr.write,read_put_other,read_put,keyByte]
    exact congrArg (fun v => v.zeroExtend 64) keySame
  · intro r pc next r30 r31
    simpa [prepared,writeAdvance,Gpr.write,read_put_other,pc,next,r30,r31] using regs r pc next
  · exact memory
  · intro addr readable away
    exact preserved addr readable away


theorem public_compare_equal_step {p : Placement} {initial s : Machine} {base : Address} {i j : Nat}
    (entry : Entry p initial base) (head : CompareHead p initial base i j s)
    (indexBound : i < 16)
    (insideSlot : j < ((view p initial).byteAt (slotAddress initial i)).toNat)
    (insideKey : j < (keyLoan initial).size)
    (equal : (view p initial).byteAt (slotAddress initial i + 8#64 + BitVec.ofNat 64 j) =
      (view p initial).byteAt ((keyLoan initial).base + BitVec.ofNat 64 j)) :
    ∃ trace t, Replay base (link initial) s trace t ∧ trace.length = 10 ∧ trace = comparePairTrace initial base i j ++ [observation initial base 35,observation initial base 36,observation initial base 37,observation initial base 38] ∧ CompareHead p initial base i (j+1) t := by
  obtain ⟨trace,u,run,len,shape,c,r30,r31,regs,memory,preserved⟩ := public_compare_load_pair entry head indexBound insideSlot insideKey
  let byte := ((view p initial).byteAt (slotAddress initial i + 8#64 + BitVec.ofNat 64 j)).zeroExtend 64
  have same31 : u.regs.get? .x31 = some byte := by simpa [byte, equal] using r31
  have same30 : u.regs.get? .x30 = some byte := r30
  obtain ⟨a,ca⟩ := c.orderAt (j := (36 : SiteIndex)) entry .x30 .x31 byte byte true false 16
    (by simpa [prepared,Gpr.read,read_put_other] using same30)
    (by simpa [prepared,Gpr.read,read_put_other] using same31) rfl (by simp) rfl
  obtain ⟨b,cb⟩ := ca.orderAt (j := (37 : SiteIndex)) entry .x31 .x30 byte byte true false 24
    (by simpa [prepared,jumpTo,Gpr.read,read_put_other] using same31)
    (by simpa [prepared,jumpTo,Gpr.read,read_put_other] using same30) rfl (by simp) rfl
  have r29 : u.regs.get? .x29 = some (BitVec.ofNat 64 j) :=
    (regs .x29 (by decide) (by decide) (by decide) (by decide)).trans head.offset
  obtain ⟨d,cd⟩ := cb.addAt (j := (38 : SiteIndex)) entry .x29 .x29 (BitVec.ofNat 64 j) 1
    (by simpa [prepared,jumpTo,Gpr.read,read_put_other] using r29) rfl rfl
  obtain ⟨e,ce⟩ := cd.jumpAt (j := (29 : SiteIndex)) entry (-34) rfl rfl
  have rn (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) (r30 : r ≠ .x30) (r31 : r ≠ .x31) :=
    regs r pc next r30 r31
  refine ⟨_,_,(((run.append a).append b).append d).append e,by simpa [List.length_append,len],by simp only [shape,List.append_assoc,List.cons_append,List.nil_append,List.singleton_append]; congr 1 <;> first | exact plain_compare_event _ _ base 35 (by decide) | exact plain_compare_event _ _ base 36 (by decide) | exact plain_compare_event _ _ base 37 (by decide) | exact plain_compare_event _ _ base 38 (by decide),ce,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try simp [prepared,writeAdvance,jumpTo,Gpr.read,Gpr.write,read_put_other,read_put,
    rn,head.index,head.length,head.state,head.key,head.keySize,head.value,head.valueSize,
    head.slot,head.slotKey,head.slotLength,BitVec.ofNat_add]
  all_goals try exact memory
  intro addr readable away
  exact preserved addr readable away

/-- When only the incoming key has ended, its prefix sorts before the slot. -/
theorem public_compare_key_end {p : Placement} {initial s : Machine} {base : Address} {i j : Nat}
    (entry : Entry p initial base) (head : CompareHead p initial base i j s)
    (insideSlot : j < ((view p initial).byteAt (slotAddress initial i)).toNat)
    (done : j = (keyLoan initial).size) :
    ∃ trace t, Replay base (link initial) s trace t ∧ trace.length = 2 ∧ trace = [observation initial base 29,observation initial base 30] ∧ Cursor p initial base 45 t ∧
      (∀ r, r ≠ .PC → r ≠ .nextPC → t.regs.get? r = s.regs.get? r) ∧
      t.mem = (spillMemory p initial 13).mem ∧
      (∀ a, Readable initial a → ¬(stack initial).Contains a →
        (view p t).byteAt a = (view p initial).byteAt a) := by
  have fit : (keyLoan initial).size < 2^64 := by have h := entry.keySize.2; simp [keyCapacity] at h; omega
  have small : j < 2^64 := by omega
  have first : decide ((((view p initial).byteAt (slotAddress initial i)).zeroExtend 64).toNat ≤
      (BitVec.ofNat 64 j).toNat) = false := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, BitVec.zeroExtend_eq_setWidth,
      BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64), insideSlot]
  obtain ⟨a,ca⟩ := head.cursor.orderAt (j := (30 : SiteIndex)) entry .x29 .x7
    (BitVec.ofNat 64 j) (((view p initial).byteAt (slotAddress initial i)).zeroExtend 64) false false 36
    (by simpa [prepared,Gpr.read,read_put_other] using head.offset)
    (by simpa [prepared,Gpr.read,read_put_other] using head.slotLength) rfl first rfl
  have second : decide ((BitVec.ofNat 64 (keyLoan initial).size).toNat ≤ (BitVec.ofNat 64 j).toNat) = true := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt fit, done]
  obtain ⟨b,cb⟩ := ca.orderAt (j := (45 : SiteIndex)) entry .x29 .x19 (BitVec.ofNat 64 j)
    (BitVec.ofNat 64 (keyLoan initial).size) false true 48
    (by simpa [prepared,jumpTo,Gpr.read,read_put_other] using head.offset)
    (by simpa [prepared,jumpTo,Gpr.read,read_put_other] using head.keySize) rfl second rfl
  refine ⟨_,_,a.append b,by rfl,by congr 1 <;> first | exact plain_compare_event _ _ base 29 (by decide) | exact plain_compare_event _ _ base 30 (by decide) | exact plain_compare_event _ _ base 39 (by decide),cb,?_,?_,?_⟩
  · intro r pc next
    simp [jumpTo,read_put_other,pc,next]
  · exact head.memory
  · intro addr readable away
    exact head.unchanged addr readable away

/-- A smaller stored byte advances to the next slot. -/
theorem public_compare_slot_less {p : Placement} {initial s : Machine} {base : Address} {i j : Nat}
    (entry : Entry p initial base) (head : CompareHead p initial base i j s)
    (indexBound : i < 16)
    (insideSlot : j < ((view p initial).byteAt (slotAddress initial i)).toNat)
    (insideKey : j < (keyLoan initial).size)
    (less : ((view p initial).byteAt (slotAddress initial i + 8#64 + BitVec.ofNat 64 j)).toNat <
      ((view p initial).byteAt ((keyLoan initial).base + BitVec.ofNat 64 j)).toNat) :
    ∃ trace t, Replay base (link initial) s trace t ∧ trace.length = 7 ∧ trace = comparePairTrace initial base i j ++ [observation initial base 35] ∧ Cursor p initial base 40 t ∧
      (∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x30 → r ≠ .x31 → t.regs.get? r = s.regs.get? r) ∧
      t.mem = (spillMemory p initial 13).mem ∧
      (∀ a, Readable initial a → ¬(stack initial).Contains a →
        (view p t).byteAt a = (view p initial).byteAt a) := by
  obtain ⟨trace,u,run,len,shape,c,r30,r31,regs,memory,preserved⟩ := public_compare_load_pair entry head indexBound insideSlot insideKey
  let left := ((view p initial).byteAt (slotAddress initial i + 8#64 + BitVec.ofNat 64 j)).zeroExtend 64
  let right := ((view p initial).byteAt ((keyLoan initial).base + BitVec.ofNat 64 j)).zeroExtend 64
  have test : decide (left.toNat < right.toNat) = true := by
    simpa [left,right,BitVec.zeroExtend_eq_setWidth,BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)] using less
  obtain ⟨a,ca⟩ := c.orderAt (j := (40 : SiteIndex)) entry .x30 .x31 left right true true 16
    (by simpa [prepared,Gpr.read,read_put_other] using r30)
    (by simpa [prepared,Gpr.read,read_put_other] using r31) rfl test rfl
  refine ⟨_,_,run.append a,by simpa [List.length_append,len],by simp only [shape,List.append_assoc,List.cons_append,List.nil_append,List.singleton_append]; congr 1 <;> first | exact plain_compare_event _ _ base 35 (by decide) | exact plain_compare_event _ _ base 36 (by decide) | exact plain_compare_event _ _ base 37 (by decide) | exact plain_compare_event _ _ base 38 (by decide),ca,?_,?_,?_⟩
  · intro r pc next r30 r31
    simpa [jumpTo,read_put_other,pc,next] using regs r pc next r30 r31
  · exact memory
  · intro addr readable away
    exact preserved addr readable away

/-- A smaller incoming byte reaches the insertion decision. -/
theorem public_compare_key_less {p : Placement} {initial s : Machine} {base : Address} {i j : Nat}
    (entry : Entry p initial base) (head : CompareHead p initial base i j s)
    (indexBound : i < 16)
    (insideSlot : j < ((view p initial).byteAt (slotAddress initial i)).toNat)
    (insideKey : j < (keyLoan initial).size)
    (less : ((view p initial).byteAt ((keyLoan initial).base + BitVec.ofNat 64 j)).toNat <
      ((view p initial).byteAt (slotAddress initial i + 8#64 + BitVec.ofNat 64 j)).toNat) :
    ∃ trace t, Replay base (link initial) s trace t ∧ trace.length = 8 ∧ trace = comparePairTrace initial base i j ++ [observation initial base 35,observation initial base 36] ∧ Cursor p initial base 45 t ∧
      (∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x30 → r ≠ .x31 → t.regs.get? r = s.regs.get? r) ∧
      t.mem = (spillMemory p initial 13).mem ∧
      (∀ a, Readable initial a → ¬(stack initial).Contains a →
        (view p t).byteAt a = (view p initial).byteAt a) := by
  obtain ⟨trace,u,run,len,shape,c,r30,r31,regs,memory,preserved⟩ := public_compare_load_pair entry head indexBound insideSlot insideKey
  let left := ((view p initial).byteAt (slotAddress initial i + 8#64 + BitVec.ofNat 64 j)).zeroExtend 64
  let right := ((view p initial).byteAt ((keyLoan initial).base + BitVec.ofNat 64 j)).zeroExtend 64
  have test : decide (right.toNat < left.toNat) = true := by
    simpa [left,right,BitVec.zeroExtend_eq_setWidth,BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)] using less
  have other : decide (left.toNat < right.toNat) = false := by
    have h : right.toNat < left.toNat := of_decide_eq_true test
    simp [show ¬left.toNat < right.toNat by omega]
  obtain ⟨a,ca⟩ := c.orderAt (j := (36 : SiteIndex)) entry .x30 .x31 left right true false 16
    (by simpa [prepared,Gpr.read,read_put_other] using r30)
    (by simpa [prepared,Gpr.read,read_put_other] using r31) rfl other rfl
  obtain ⟨b,cb⟩ := ca.orderAt (j := (45 : SiteIndex)) entry .x31 .x30 right left true true 24
    (by simpa [prepared,jumpTo,Gpr.read,read_put_other] using r31)
    (by simpa [prepared,jumpTo,Gpr.read,read_put_other] using r30) rfl test rfl
  refine ⟨_,_,(run.append a).append b,by simpa [List.length_append,len],by simp only [shape,List.append_assoc,List.cons_append,List.nil_append,List.singleton_append]; congr 1 <;> first | exact plain_compare_event _ _ base 35 (by decide) | exact plain_compare_event _ _ base 36 (by decide) | exact plain_compare_event _ _ base 37 (by decide) | exact plain_compare_event _ _ base 38 (by decide),cb,?_,?_,?_⟩
  · intro r pc next r30 r31
    simpa [jumpTo,read_put_other,pc,next] using regs r pc next r30 r31
  · exact memory
  · intro addr readable away
    exact preserved addr readable away


theorem public_compare_slot_equal {p : Placement} {initial s : Machine} {base : Address} {i j : Nat}
    (entry : Entry p initial base) (head : CompareHead p initial base i j s)
    (done : ((view p initial).byteAt (slotAddress initial i)).toNat ≤ j)
    (bound : j ≤ (keyLoan initial).size)
    (lengths : ((view p initial).byteAt (slotAddress initial i)).toNat = (keyLoan initial).size) :
    ∃ trace t, Replay base (link initial) s trace t ∧ trace.length = 2 ∧ trace = [observation initial base 29,observation initial base 39] ∧ Cursor p initial base 60 t ∧
      (∀ r, r ≠ .PC → r ≠ .nextPC → t.regs.get? r = s.regs.get? r) ∧
      t.mem = (spillMemory p initial 13).mem ∧
      (∀ a, Readable initial a → ¬(stack initial).Contains a →
        (view p t).byteAt a = (view p initial).byteAt a) := by
  obtain ⟨a,ca⟩ := compare_slot_end entry head done bound
  let left := ((view p initial).byteAt (slotAddress initial i)).zeroExtend 64
  let right := BitVec.ofNat 64 (keyLoan initial).size
  have fit : (keyLoan initial).size < 2^64 := by have h := entry.keySize.2; simp [keyCapacity] at h; omega
  have leftNat : left.toNat = ((view p initial).byteAt (slotAddress initial i)).toNat := by
    simp [left,BitVec.zeroExtend_eq_setWidth,BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
  have rightNat : right.toNat = (keyLoan initial).size := by simp [right,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
  have eq : left = right := BitVec.eq_of_toNat_eq (by rw [leftNat,rightNat]; exact lengths)
  have test : decide (left = right) = true := by simp [eq]
  obtain ⟨b,cb⟩ := ca.equalAt (j := (60 : SiteIndex)) entry .x7 .x19 left right true 64
    (by simpa [prepared,jumpTo,Gpr.read,read_put_other,left] using head.slotLength)
    (by simpa [prepared,jumpTo,Gpr.read,read_put_other,right] using head.keySize) rfl test rfl
  refine ⟨_,_,a.append b,by rfl,by congr 1 <;> first | exact plain_compare_event _ _ base 29 (by decide) | exact plain_compare_event _ _ base 30 (by decide) | exact plain_compare_event _ _ base 39 (by decide),cb,?_,?_,?_⟩
  · intro r pc next
    simp [jumpTo,read_put_other,pc,next]
  · exact head.memory
  · intro addr readable away
    exact head.unchanged addr readable away

theorem public_compare_slot_shorter {p : Placement} {initial s : Machine} {base : Address} {i j : Nat}
    (entry : Entry p initial base) (head : CompareHead p initial base i j s)
    (done : ((view p initial).byteAt (slotAddress initial i)).toNat ≤ j)
    (bound : j ≤ (keyLoan initial).size)
    (lengths : ((view p initial).byteAt (slotAddress initial i)).toNat < (keyLoan initial).size) :
    ∃ trace t, Replay base (link initial) s trace t ∧ trace.length = 2 ∧ trace = [observation initial base 29,observation initial base 39] ∧ Cursor p initial base 40 t ∧
      (∀ r, r ≠ .PC → r ≠ .nextPC → t.regs.get? r = s.regs.get? r) ∧
      t.mem = (spillMemory p initial 13).mem ∧
      (∀ a, Readable initial a → ¬(stack initial).Contains a →
        (view p t).byteAt a = (view p initial).byteAt a) := by
  obtain ⟨a,ca⟩ := compare_slot_end entry head done bound
  let left := ((view p initial).byteAt (slotAddress initial i)).zeroExtend 64
  let right := BitVec.ofNat 64 (keyLoan initial).size
  have fit : (keyLoan initial).size < 2^64 := by have h := entry.keySize.2; simp [keyCapacity] at h; omega
  have leftNat : left.toNat = ((view p initial).byteAt (slotAddress initial i)).toNat := by
    simp [left,BitVec.zeroExtend_eq_setWidth,BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
  have rightNat : right.toNat = (keyLoan initial).size := by simp [right,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
  have ne : left ≠ right := by intro eq; have eqNat := congrArg BitVec.toNat eq; rw [leftNat,rightNat] at eqNat; omega
  have test : decide (left = right) = false := by simp [ne]
  obtain ⟨b,cb⟩ := ca.equalAt (j := (40 : SiteIndex)) entry .x7 .x19 left right false 64
    (by simpa [prepared,jumpTo,Gpr.read,read_put_other,left] using head.slotLength)
    (by simpa [prepared,jumpTo,Gpr.read,read_put_other,right] using head.keySize) rfl test rfl
  refine ⟨_,_,a.append b,by rfl,by congr 1 <;> first | exact plain_compare_event _ _ base 29 (by decide) | exact plain_compare_event _ _ base 30 (by decide) | exact plain_compare_event _ _ base 39 (by decide),cb,?_,?_,?_⟩
  · intro r pc next
    simp [jumpTo,read_put_other,pc,next]
  · exact head.memory
  · intro addr readable away
    exact head.unchanged addr readable away


def comparisonTrace (p : Placement) (s : Machine) (base : Address) (i j : Nat) : Nat → List Access
  | 0 => []
  | fuel + 1 =>
    let slotLen := ((view p s).byteAt (slotAddress s i)).toNat
    let keyLen := (keyLoan s).size
    if slotLen ≤ j then [observation s base 29,observation s base 39]
    else if keyLen ≤ j then [observation s base 29,observation s base 30]
    else
      let a := ((view p s).byteAt (slotAddress s i + 8#64 + BitVec.ofNat 64 j)).toNat
      let b := ((view p s).byteAt ((keyLoan s).base + BitVec.ofNat 64 j)).toNat
      if a < b then comparePairTrace s base i j ++ [observation s base 35]
      else if b < a then comparePairTrace s base i j ++ [observation s base 35,observation s base 36]
      else comparePairTrace s base i j ++ [observation s base 35,observation s base 36,observation s base 37,observation s base 38] ++ comparisonTrace p s base i (j+1) fuel

private theorem public_exit_of_registers {p : Placement} {initial s t : Machine} {base : Address} {i j : Nat}
    (head : CompareHead p initial base i j s) (result : Ordering)
    (cursor : Cursor p initial base (resultSite result) t)
    (regs : ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x30 → r ≠ .x31 → t.regs.get? r = s.regs.get? r)
    (spill : t.mem = (spillMemory p initial 13).mem)
    (memory : ∀ a, Readable initial a → ¬(stack initial).Contains a →
      (view p t).byteAt a = (view p initial).byteAt a) : CompareExit p initial base i result t := by
  refine ⟨cursor,?_,?_,?_,?_,?_,?_,?_,spill,memory⟩
  all_goals first
    | exact (regs _ (by decide) (by decide) (by decide) (by decide)).trans head.index
    | exact (regs _ (by decide) (by decide) (by decide) (by decide)).trans head.length
    | exact (regs _ (by decide) (by decide) (by decide) (by decide)).trans head.state
    | exact (regs _ (by decide) (by decide) (by decide) (by decide)).trans head.key
    | exact (regs _ (by decide) (by decide) (by decide) (by decide)).trans head.keySize
    | exact (regs _ (by decide) (by decide) (by decide) (by decide)).trans head.value
    | exact (regs _ (by decide) (by decide) (by decide) (by decide)).trans head.valueSize

theorem public_compare_loop {p : Placement} {initial s : Machine} {base : Address} {i j : Nat}
    (entry : Entry p initial base) (head : CompareHead p initial base i j s)
    (indexBound : i < 16) (bound : j ≤ (keyLoan initial).size) (fuel : Nat)
    (enough : (keyLoan initial).size - j < fuel) :
    ∃ trace t, Replay base (link initial) s trace t ∧ trace.length ≤ 10 * fuel ∧ trace = comparisonTrace p initial base i j fuel ∧
      CompareExit p initial base i (comparison p initial i j fuel) t := by
  induction fuel generalizing j s with
  | zero => omega
  | succ fuel ih =>
    simp only [comparison,comparisonTrace]
    by_cases slotEnd : ((view p initial).byteAt (slotAddress initial i)).toNat ≤ j
    · simp only [slotEnd, if_true]
      by_cases same : ((view p initial).byteAt (slotAddress initial i)).toNat = (keyLoan initial).size
      · simp only [same, if_true]
        obtain ⟨trace,t,run,len,shape,c,regs,spill,mem⟩ := public_compare_slot_equal entry head slotEnd bound same
        exact ⟨trace,t,run,by omega,shape,public_exit_of_registers head .eq c (fun r a b _ _ => regs r a b) spill mem⟩
      · simp only [same, if_false]
        have less : ((view p initial).byteAt (slotAddress initial i)).toNat < (keyLoan initial).size := by omega
        obtain ⟨trace,t,run,len,shape,c,regs,spill,mem⟩ := public_compare_slot_shorter entry head slotEnd bound less
        exact ⟨trace,t,run,by omega,shape,public_exit_of_registers head .lt c (fun r a b _ _ => regs r a b) spill mem⟩
    · simp only [slotEnd, if_false]
      have insideSlot : j < ((view p initial).byteAt (slotAddress initial i)).toNat := by omega
      by_cases keyEnd : (keyLoan initial).size ≤ j
      · simp only [keyEnd, if_true]
        obtain ⟨trace,t,run,len,shape,c,regs,spill,mem⟩ := public_compare_key_end entry head insideSlot (by omega)
        exact ⟨trace,t,run,by omega,shape,public_exit_of_registers head .gt c (fun r a b _ _ => regs r a b) spill mem⟩
      · simp only [keyEnd, if_false]
        have insideKey : j < (keyLoan initial).size := by omega
        by_cases leftLess : ((view p initial).byteAt (slotAddress initial i + 8#64 + BitVec.ofNat 64 j)).toNat <
            ((view p initial).byteAt ((keyLoan initial).base + BitVec.ofNat 64 j)).toNat
        · simp only [leftLess, if_true]
          obtain ⟨trace,t,run,len,shape,c,regs,spill,mem⟩ := public_compare_slot_less entry head indexBound insideSlot insideKey leftLess
          exact ⟨trace,t,run,by omega,shape,public_exit_of_registers head .lt c regs spill mem⟩
        · simp only [leftLess, if_false]
          by_cases rightLess : ((view p initial).byteAt ((keyLoan initial).base + BitVec.ofNat 64 j)).toNat <
              ((view p initial).byteAt (slotAddress initial i + 8#64 + BitVec.ofNat 64 j)).toNat
          · simp only [rightLess, if_true]
            obtain ⟨trace,t,run,len,shape,c,regs,spill,mem⟩ := public_compare_key_less entry head indexBound insideSlot insideKey rightLess
            exact ⟨trace,t,run,by omega,shape,public_exit_of_registers head .gt c regs spill mem⟩
          · simp only [rightLess, if_false]
            have same : (view p initial).byteAt (slotAddress initial i + 8#64 + BitVec.ofNat 64 j) =
                (view p initial).byteAt ((keyLoan initial).base + BitVec.ofNat 64 j) :=
              BitVec.eq_of_toNat_eq (by omega)
            obtain ⟨first,u,run,len,shape,next⟩ := public_compare_equal_step entry head indexBound insideSlot insideKey same
            obtain ⟨rest,t,follow,restLen,tailShape,exit⟩ := ih next (by omega) (by omega)
            exact ⟨first ++ rest,t,run.append follow,by simp only [List.length_append]; omega,by rw [shape,tailShape],exit⟩




theorem public_count {p q : Placement} {s t : Machine} (pub : SamePublic p q s t) : count p s = count q t := by
  have same := congrArg List.length pub.keys
  simpa [oldEntries,entries] using same

theorem public_slot_key {p q : Placement} {s t : Machine} (pub : SamePublic p q s t)
    {i : Nat} (inside : i < count p s) : (readSlot p s s i).key = (readSlot q t t i).key := by
  have counts := public_count pub
  have fitRight : i < count q t := by rw [← counts]; exact inside
  have same := congrArg (fun l => l[i]?) pub.keys
  simpa [oldEntries,entries,inside,fitRight,counts, List.getElem?_range] using same

theorem public_slot_length {p q : Placement} {s t : Machine} (pub : SamePublic p q s t)
    {i : Nat} (inside : i < count p s) :
    ((view p s).byteAt (slotAddress s i)).toNat = ((view q t).byteAt (slotAddress t i)).toNat := by
  have same := congrArg List.length (public_slot_key pub inside)
  simpa [readSlot,bytes,slotByte] using same

theorem public_slot_byte {p q : Placement} {s t : Machine} (pub : SamePublic p q s t)
    {i j : Nat} (inside : i < count p s) (fit : j < ((view p s).byteAt (slotAddress s i)).toNat) :
    (view p s).byteAt (slotAddress s i + 8#64 + BitVec.ofNat 64 j) =
      (view q t).byteAt (slotAddress t i + 8#64 + BitVec.ofNat 64 j) := by
  have fitRight : j < ((view q t).byteAt (slotAddress t i)).toNat := by rw [← public_slot_length pub inside]; exact fit
  have same := congrArg (fun l => l[j]?) (public_slot_key pub inside)
  simpa [readSlot,bytes,slotByte,keyOffset,fit,fitRight] using same

theorem public_input_byte {p q : Placement} {s t : Machine} (pub : SamePublic p q s t)
    {j : Nat} (fit : j < (keyLoan s).size) :
    (view p s).byteAt ((keyLoan s).base + BitVec.ofNat 64 j) =
      (view q t).byteAt ((keyLoan t).base + BitVec.ofNat 64 j) := by
  have fitRight : j < (keyLoan t).size := by rw [← pub.keyLoan]; exact fit
  have same := congrArg (fun l => l[j]?) pub.key
  simpa [input,bytes,fit,fitRight] using same


theorem compare_pair_trace_public {p q : Placement} {s t : Machine} {base : Address} {i j : Nat}
    (pub : SamePublic p q s t) : comparePairTrace s base i j = comparePairTrace t base i j := by
  have slot : slotAddress s i = slotAddress t i := by simp [slotAddress,tableAddress,pub.state]
  unfold comparePairTrace
  rw [slot,pub.keyLoan]
  repeat first
    | rw [plain_compare_event s t base 29 (by decide)]
    | rw [plain_compare_event s t base 30 (by decide)]
    | rw [plain_compare_event s t base 31 (by decide)]
    | rw [plain_compare_event s t base 33 (by decide)]

theorem comparison_trace_public {p q : Placement} {s t : Machine} {base : Address} {i : Nat}
    (pub : SamePublic p q s t) (inside : i < count p s) (j fuel : Nat) :
    comparisonTrace p s base i j fuel = comparisonTrace q t base i j fuel := by
  induction fuel generalizing j with
  | zero => rfl
  | succ fuel ih =>
    simp only [comparisonTrace]
    have slotLen := public_slot_length pub inside
    have keyLen := congrArg Region.size pub.keyLoan
    rw [slotLen,keyLen]
    by_cases slotEnd : ((view q t).byteAt (slotAddress t i)).toNat ≤ j
    · simp only [slotEnd,if_true]
      rw [plain_compare_event s t base 29 (by decide),plain_compare_event s t base 39 (by decide)]
    · simp only [slotEnd,if_false]
      by_cases keyEnd : (keyLoan t).size ≤ j
      · simp only [keyEnd,if_true]
        rw [plain_compare_event s t base 29 (by decide),plain_compare_event s t base 30 (by decide)]
      · simp only [keyEnd,if_false]
        have slotFit : j < ((view p s).byteAt (slotAddress s i)).toNat := by omega
        have keyFit : j < (keyLoan s).size := by omega
        rw [public_slot_byte pub inside slotFit,public_input_byte pub keyFit]
        rw [compare_pair_trace_public pub]
        repeat first
          | rw [plain_compare_event s t base 35 (by decide)]
          | rw [plain_compare_event s t base 36 (by decide)]
          | rw [plain_compare_event s t base 37 (by decide)]
          | rw [plain_compare_event s t base 38 (by decide)]
        split <;> first | rfl | (split <;> first | rfl | rw [ih])

end Discv5.EntrySet.RISCV64
