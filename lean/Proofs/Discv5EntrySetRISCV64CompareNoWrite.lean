import Proofs.Discv5EntrySetRISCV64Public

namespace Discv5.EntrySet.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

def NoWrites (trace : List Access) : Prop := ∀ e ∈ trace, e.write = none


theorem nowrite_compare_within {p : Placement} {initial s : Machine} {base : Address} {i j : Nat}
    (entry : Entry p initial base) (head : CompareHead p initial base i j s)
    (insideSlot : j < ((view p initial).byteAt (slotAddress initial i)).toNat)
    (insideKey : j < (keyLoan initial).size) :
    ∃ trace t, Replay base (link initial) s trace t ∧ trace.length = 2 ∧ NoWrites trace ∧ Cursor p initial base 31 t ∧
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
  refine ⟨_,_,a.append b,by rfl,by simp only [NoWrites,List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil, false_implies, forall_const, and_true]; repeat' first | rfl | constructor; all_goals simp; all_goals repeat' first | exact writes | rfl | constructor,cb,?_,?_,?_,?_,?_,?_⟩
  all_goals try simp [jumpTo,read_put_other,head.slotKey,head.key,head.offset]
  · intro r pc next
    simp [jumpTo,read_put_other,pc,next]
  · exact head.memory
  · intro addr readable away
    exact head.unchanged addr readable away

/-- Fetch one byte from each key under the actual ordinary-RAM grants. -/
theorem nowrite_compare_load_pair {p : Placement} {initial s : Machine} {base : Address} {i j : Nat}
    (entry : Entry p initial base) (head : CompareHead p initial base i j s)
    (indexBound : i < 16)
    (insideSlot : j < ((view p initial).byteAt (slotAddress initial i)).toNat)
    (insideKey : j < (keyLoan initial).size) :
    ∃ trace t, Replay base (link initial) s trace t ∧ trace.length = 6 ∧ NoWrites trace ∧ Cursor p initial base 35 t ∧
      t.regs.get? .x30 = some (((view p initial).byteAt (slotAddress initial i + 8#64 + BitVec.ofNat 64 j)).zeroExtend 64) ∧
      t.regs.get? .x31 = some (((view p initial).byteAt ((keyLoan initial).base + BitVec.ofNat 64 j)).zeroExtend 64) ∧
      (∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x30 → r ≠ .x31 → t.regs.get? r = s.regs.get? r) ∧
      t.mem = (spillMemory p initial 13).mem ∧
      (∀ a, Readable initial a → ¬(stack initial).Contains a →
        (view p t).byteAt a = (view p initial).byteAt a) := by
  obtain ⟨trace,u,run,len,writes,c,r28,r18,r29,regs,memory,preserved⟩ := nowrite_compare_within entry head insideSlot insideKey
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
  refine ⟨_,_,(((run.append a).append b).append d).append e,by simpa [List.length_append,len],by simp only [NoWrites,List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil, false_implies, forall_const, and_true] at writes ⊢; repeat' first | exact writes | rfl | constructor; all_goals simp; all_goals repeat' first | exact writes | rfl | constructor,ce,?_,?_,?_,?_,?_⟩
  · simp [prepared,writeAdvance,Gpr.write,read_put_other,read_put,slotByte]
    exact congrArg (fun v => v.zeroExtend 64) slotSame
  · simp [prepared,writeAdvance,Gpr.write,read_put_other,read_put,keyByte]
    exact congrArg (fun v => v.zeroExtend 64) keySame
  · intro r pc next r30 r31
    simpa [prepared,writeAdvance,Gpr.write,read_put_other,pc,next,r30,r31] using regs r pc next
  · exact memory
  · intro addr readable away
    exact preserved addr readable away

/-- Equal key bytes advance the comparison without changing either input. -/
theorem nowrite_compare_equal_step {p : Placement} {initial s : Machine} {base : Address} {i j : Nat}
    (entry : Entry p initial base) (head : CompareHead p initial base i j s)
    (indexBound : i < 16)
    (insideSlot : j < ((view p initial).byteAt (slotAddress initial i)).toNat)
    (insideKey : j < (keyLoan initial).size)
    (equal : (view p initial).byteAt (slotAddress initial i + 8#64 + BitVec.ofNat 64 j) =
      (view p initial).byteAt ((keyLoan initial).base + BitVec.ofNat 64 j)) :
    ∃ trace t, Replay base (link initial) s trace t ∧ trace.length = 10 ∧ NoWrites trace ∧ CompareHead p initial base i (j+1) t := by
  obtain ⟨trace,u,run,len,writes,c,r30,r31,regs,memory,preserved⟩ := nowrite_compare_load_pair entry head indexBound insideSlot insideKey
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
  refine ⟨_,_,(((run.append a).append b).append d).append e,by simpa [List.length_append,len],by simp only [NoWrites,List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil, false_implies, forall_const, and_true] at writes ⊢; repeat' first | exact writes | rfl | constructor; all_goals simp; all_goals repeat' first | exact writes | rfl | constructor,ce,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try simp [prepared,writeAdvance,jumpTo,Gpr.read,Gpr.write,read_put_other,read_put,
    rn,head.index,head.length,head.state,head.key,head.keySize,head.value,head.valueSize,
    head.slot,head.slotKey,head.slotLength,BitVec.ofNat_add]
  all_goals try exact memory
  intro addr readable away
  exact preserved addr readable away

/-- When only the incoming key has ended, its prefix sorts before the slot. -/
theorem nowrite_compare_key_end {p : Placement} {initial s : Machine} {base : Address} {i j : Nat}
    (entry : Entry p initial base) (head : CompareHead p initial base i j s)
    (insideSlot : j < ((view p initial).byteAt (slotAddress initial i)).toNat)
    (done : j = (keyLoan initial).size) :
    ∃ trace t, Replay base (link initial) s trace t ∧ trace.length = 2 ∧ NoWrites trace ∧ Cursor p initial base 45 t ∧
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
  refine ⟨_,_,a.append b,by rfl,by simp only [NoWrites,List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil, false_implies, forall_const, and_true]; repeat' first | rfl | constructor; all_goals simp; all_goals repeat' first | exact writes | rfl | constructor,cb,?_,?_,?_⟩
  · intro r pc next
    simp [jumpTo,read_put_other,pc,next]
  · exact head.memory
  · intro addr readable away
    exact head.unchanged addr readable away

/-- A smaller stored byte advances to the next slot. -/
theorem nowrite_compare_slot_less {p : Placement} {initial s : Machine} {base : Address} {i j : Nat}
    (entry : Entry p initial base) (head : CompareHead p initial base i j s)
    (indexBound : i < 16)
    (insideSlot : j < ((view p initial).byteAt (slotAddress initial i)).toNat)
    (insideKey : j < (keyLoan initial).size)
    (less : ((view p initial).byteAt (slotAddress initial i + 8#64 + BitVec.ofNat 64 j)).toNat <
      ((view p initial).byteAt ((keyLoan initial).base + BitVec.ofNat 64 j)).toNat) :
    ∃ trace t, Replay base (link initial) s trace t ∧ trace.length = 7 ∧ NoWrites trace ∧ Cursor p initial base 40 t ∧
      (∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x30 → r ≠ .x31 → t.regs.get? r = s.regs.get? r) ∧
      t.mem = (spillMemory p initial 13).mem ∧
      (∀ a, Readable initial a → ¬(stack initial).Contains a →
        (view p t).byteAt a = (view p initial).byteAt a) := by
  obtain ⟨trace,u,run,len,writes,c,r30,r31,regs,memory,preserved⟩ := nowrite_compare_load_pair entry head indexBound insideSlot insideKey
  let left := ((view p initial).byteAt (slotAddress initial i + 8#64 + BitVec.ofNat 64 j)).zeroExtend 64
  let right := ((view p initial).byteAt ((keyLoan initial).base + BitVec.ofNat 64 j)).zeroExtend 64
  have test : decide (left.toNat < right.toNat) = true := by
    simpa [left,right,BitVec.zeroExtend_eq_setWidth,BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)] using less
  obtain ⟨a,ca⟩ := c.orderAt (j := (40 : SiteIndex)) entry .x30 .x31 left right true true 16
    (by simpa [prepared,Gpr.read,read_put_other] using r30)
    (by simpa [prepared,Gpr.read,read_put_other] using r31) rfl test rfl
  refine ⟨_,_,run.append a,by simpa [List.length_append,len],by
    simp only [NoWrites,List.forall_mem_append,List.forall_mem_cons] at writes ⊢
    exact ⟨writes,rfl,by simp⟩,ca,?_,?_,?_⟩
  · intro r pc next r30 r31
    simpa [jumpTo,read_put_other,pc,next] using regs r pc next r30 r31
  · exact memory
  · intro addr readable away
    exact preserved addr readable away

/-- A smaller incoming byte reaches the insertion decision. -/
theorem nowrite_compare_key_less {p : Placement} {initial s : Machine} {base : Address} {i j : Nat}
    (entry : Entry p initial base) (head : CompareHead p initial base i j s)
    (indexBound : i < 16)
    (insideSlot : j < ((view p initial).byteAt (slotAddress initial i)).toNat)
    (insideKey : j < (keyLoan initial).size)
    (less : ((view p initial).byteAt ((keyLoan initial).base + BitVec.ofNat 64 j)).toNat <
      ((view p initial).byteAt (slotAddress initial i + 8#64 + BitVec.ofNat 64 j)).toNat) :
    ∃ trace t, Replay base (link initial) s trace t ∧ trace.length = 8 ∧ NoWrites trace ∧ Cursor p initial base 45 t ∧
      (∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x30 → r ≠ .x31 → t.regs.get? r = s.regs.get? r) ∧
      t.mem = (spillMemory p initial 13).mem ∧
      (∀ a, Readable initial a → ¬(stack initial).Contains a →
        (view p t).byteAt a = (view p initial).byteAt a) := by
  obtain ⟨trace,u,run,len,writes,c,r30,r31,regs,memory,preserved⟩ := nowrite_compare_load_pair entry head indexBound insideSlot insideKey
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
  refine ⟨_,_,(run.append a).append b,by simpa [List.length_append,len],by simp only [NoWrites,List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil, false_implies, forall_const, and_true] at writes ⊢; repeat' first | exact writes | rfl | constructor; all_goals simp; all_goals repeat' first | exact writes | rfl | constructor,cb,?_,?_,?_⟩
  · intro r pc next r30 r31
    simpa [jumpTo,read_put_other,pc,next] using regs r pc next r30 r31
  · exact memory
  · intro addr readable away
    exact preserved addr readable away


theorem nowrite_compare_slot_equal {p : Placement} {initial s : Machine} {base : Address} {i j : Nat}
    (entry : Entry p initial base) (head : CompareHead p initial base i j s)
    (done : ((view p initial).byteAt (slotAddress initial i)).toNat ≤ j)
    (bound : j ≤ (keyLoan initial).size)
    (lengths : ((view p initial).byteAt (slotAddress initial i)).toNat = (keyLoan initial).size) :
    ∃ trace t, Replay base (link initial) s trace t ∧ trace.length = 2 ∧ NoWrites trace ∧ Cursor p initial base 60 t ∧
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
  refine ⟨_,_,a.append b,by rfl,by simp only [NoWrites,List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil, false_implies, forall_const, and_true]; repeat' first | rfl | constructor; all_goals simp; all_goals repeat' first | exact writes | rfl | constructor,cb,?_,?_,?_⟩
  · intro r pc next
    simp [jumpTo,read_put_other,pc,next]
  · exact head.memory
  · intro addr readable away
    exact head.unchanged addr readable away

theorem nowrite_compare_slot_shorter {p : Placement} {initial s : Machine} {base : Address} {i j : Nat}
    (entry : Entry p initial base) (head : CompareHead p initial base i j s)
    (done : ((view p initial).byteAt (slotAddress initial i)).toNat ≤ j)
    (bound : j ≤ (keyLoan initial).size)
    (lengths : ((view p initial).byteAt (slotAddress initial i)).toNat < (keyLoan initial).size) :
    ∃ trace t, Replay base (link initial) s trace t ∧ trace.length = 2 ∧ NoWrites trace ∧ Cursor p initial base 40 t ∧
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
  refine ⟨_,_,a.append b,by rfl,by simp only [NoWrites,List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil, false_implies, forall_const, and_true]; repeat' first | rfl | constructor; all_goals simp; all_goals repeat' first | exact writes | rfl | constructor,cb,?_,?_,?_⟩
  · intro r pc next
    simp [jumpTo,read_put_other,pc,next]
  · exact head.memory
  · intro addr readable away
    exact head.unchanged addr readable away

end Discv5.EntrySet.RISCV64
