import Proofs.Discv5EntrySetRISCV64Decision
import Proofs.Discv5EntrySetRISCV64Invoke
import Proofs.Discv5EntrySetRISCV64Geometry
import Proofs.Discv5EntrySetRISCV64Readback
import Proofs.Discv5EntrySetRISCV64Return
import Proofs.Discv5EntrySetRISCV64Full
import Proofs.Discv5EntrySetRISCV64Native

namespace Discv5.EntrySet.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.CandidateFind.RISCV64 (lowProduct)
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

structure ShiftRegisters (p : Placement) (initial : Machine) (base : Address) (index current : Nat)
    (s : Machine) : Prop where
  cursor : Cursor p initial base 48 s
  spills : SpillIntact p initial s
  state : s.regs.get? .x9 = some (stateAddress initial)
  key : s.regs.get? .x18 = some (keyLoan initial).base
  keySize : s.regs.get? .x19 = some (BitVec.ofNat 64 (keyLoan initial).size)
  value : s.regs.get? .x20 = some (valueLoan initial).base
  valueSize : s.regs.get? .x21 = some (BitVec.ofNat 64 (valueLoan initial).size)
  index : s.regs.get? .x22 = some (BitVec.ofNat 64 index)
  count : s.regs.get? .x23 = some (mappedBytes (view p initial) (countAddress initial) 8)
  current : s.regs.get? .x24 = some (BitVec.ofNat 64 current)

theorem CopyEffect.keepSpills {p : Placement} {initial before after : Machine} {base src dst : Address} {n : Nat}
    (entry : Entry p initial base) (copy : CopyEffect p initial before after src dst n)
    (table : ∀ a, (⟨dst,n⟩ : Region).Contains a → (table initial).Contains a)
    (spill : SpillIntact p initial before) : SpillIntact p initial after := by
  intro a inside
  have away : ¬(⟨dst,n⟩ : Region).Contains a := fun hit =>
    entry.stackApart (Discv5.EntrySet.RISCV64.table initial) (by simp) a inside (table a hit)
  exact (copy.outside a away (.inl ⟨Discv5.EntrySet.RISCV64.stack initial,by simp [readRegions],inside⟩)).trans (spill a inside)

private theorem scale_product (i : Nat) (bound : i < 16) :
    mult_to_bits_half lowProduct.signed_rs1 lowProduct.signed_rs2 (BitVec.ofNat 64 i) 96#64 lowProduct.result_part =
      BitVec.ofNat 64 (i * 96) := by
  have finite : ∀ j : Fin 16,
      mult_to_bits_half lowProduct.signed_rs1 lowProduct.signed_rs2 (BitVec.ofNat 64 j.val)
        96#64 lowProduct.result_part = BitVec.ofNat 64 (j.val * 96) := by decide +kernel
  exact finite ⟨i, bound⟩

private theorem dec_index {j : Nat} (positive : 0 < j) :
    BitVec.ofNat 64 j + (-1#12).signExtend 64 = BitVec.ofNat 64 (j - 1) := by
  have step : BitVec.ofNat 64 j = BitVec.ofNat 64 (j - 1) + 1#64 := by
    rw [show (1#64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, Nat.sub_add_cancel positive]
  rw [step, BitVec.add_assoc]
  exact BitVec.add_zero _

private theorem previous_slot (s : Machine) {j : Nat} (positive : 0 < j) :
    slotAddress s j + (-96#12).signExtend 64 = slotAddress s (j - 1) := by
  have num : 96 * j = 96 * (j - 1) + 96 := by omega
  simp only [slotAddress,tableAddress,entriesOffset,slotSize]
  rw [num, BitVec.ofNat_add]
  simp only [BitVec.add_assoc]
  have cancel : (96#64) + (-96#12).signExtend 64 = 0 := by decide
  rw [cancel]
  simp

theorem shift_step_count {p : Placement} {initial s : Machine} {base : Address} {i j : Nat}
    (entry : Entry p initial base) (checked : Equal Discv5.Copy.RISCV64.requirements)
    (start : ShiftRegisters p initial base i j s) (more : i < j) (fit : j < 16) :
    ∃ trace t, Replay base (link initial) s trace t ∧ ShiftRegisters p initial base i (j-1) t ∧
      (∀ k < 96, (view p t).byteAt (slotAddress initial j + BitVec.ofNat 64 k) =
        (view p s).byteAt (slotAddress initial (j-1) + BitVec.ofNat 64 k)) ∧
      (∀ a, ¬(slotRegion initial j).Contains a → (Readable initial a ∨ Writable initial a) →
        t.mem[(p.physical a).toNat]? = s.mem[(p.physical a).toNat]?) ∧ trace.length = 684 := by
  let index := BitVec.ofNat 64 i
  let current := BitVec.ofNat 64 j
  have previousFit : j - 1 < 16 := by omega
  have branchTest : (if false then decide (index.toNat < current.toNat)
      else decide (current.toNat ≤ index.toNat)) = false := by
    change decide ((BitVec.ofNat 64 j).toNat ≤ (BitVec.ofNat 64 i).toNat) = false
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2^64 by omega),
      Nat.mod_eq_of_lt (show i < 2^64 by omega)]
    exact decide_eq_false (Nat.not_le_of_lt more)
  obtain ⟨a, ca⟩ := start.cursor.orderAt (j := (49 : SiteIndex)) entry .x22 .x24 index current false false 34
    (by simpa [prepared,Gpr.read,read_put_other] using start.index)
    (by simpa [prepared,Gpr.read,read_put_other] using start.current) rfl branchTest rfl
  obtain ⟨b, cb⟩ := ca.addAt (j := (50 : SiteIndex)) entry .x5 .zero 0 96 rfl rfl rfl
  obtain ⟨c, cc⟩ := cb.multiplyAt (j := (51 : SiteIndex)) entry .x5 .x24 .x5 current 96
    (by simpa [prepared,Gpr.read,Gpr.write,writeAdvance,jumpTo,read_put_other] using start.current)
    (by simp [prepared,Gpr.read,Gpr.write,writeAdvance,read_put_other,read_put]) rfl rfl
  obtain ⟨d, cd⟩ := cc.addAt (j := (52 : SiteIndex)) entry .x10 .x9 (stateAddress initial) 504
    (by simpa [prepared,Gpr.read,Gpr.write,writeAdvance,jumpTo,read_put_other] using start.state) rfl rfl
  obtain ⟨e, ce⟩ := cd.sumAt (j := (53 : SiteIndex)) entry .x10 .x10 .x5
    (stateAddress initial + 504#64) (BitVec.ofNat 64 (j*96))
    (by simp [prepared,Gpr.read,Gpr.write,writeAdvance,read_put_other,read_put])
    (by simp [prepared,Gpr.read,Gpr.write,writeAdvance,read_put_other,read_put,current,scale_product j fit]) rfl rfl
  obtain ⟨f, cf⟩ := ce.addAt (j := (54 : SiteIndex)) entry .x11 .x10 (slotAddress initial j) (-96)
    (by simp [prepared,Gpr.read,Gpr.write,writeAdvance,read_put_other,read_put,slotAddress,tableAddress,entriesOffset,slotSize,Nat.mul_comm]) rfl rfl
  obtain ⟨g, cg⟩ := cf.addAt (j := (55 : SiteIndex)) entry .x12 .zero 0 96 rfl rfl rfl
  let t49 := jumpTo s (sitePC base 49)
  let t50 := writeAdvance base 49 t49 .x5 (0 + (96#12).signExtend 64) (sitePC base 50)
  let t51 := writeAdvance base 50 t50 .x5
    (mult_to_bits_half lowProduct.signed_rs1 lowProduct.signed_rs2 current 96#64 lowProduct.result_part) (sitePC base 51)
  let t52 := writeAdvance base 51 t51 .x10 (stateAddress initial + (504#12).signExtend 64) (sitePC base 52)
  let t53 := writeAdvance base 52 t52 .x10 (stateAddress initial + 504#64 + BitVec.ofNat 64 (j*96)) (sitePC base 53)
  let t54 := writeAdvance base 53 t53 .x11 (slotAddress initial j + (-96#12).signExtend 64) (sitePC base 54)
  let t55 := writeAdvance base 54 t54 .x12 (0 + (96#12).signExtend 64) (sitePC base 55)
  have gotDst : t55.regs.get? .x10 = some (slotAddress initial j) := by
    simp [t55,t54,t53,prepared,Gpr.write,writeAdvance,read_put_other,read_put,
      slotAddress,tableAddress,entriesOffset,slotSize,Nat.mul_comm]
  have gotSrc : t55.regs.get? .x11 = some (slotAddress initial (j-1)) := by
    rw [← previous_slot initial (by omega : 0 < j)]
    simp [t55,t54,prepared,Gpr.write,writeAdvance,read_put_other,read_put]
  have gotLen : t55.regs.get? .x12 = some (BitVec.ofNat 64 96) := by
    simp [t55,prepared,Gpr.write,writeAdvance,read_put_other,read_put]
  obtain ⟨callTrace,u,call,after,copied,callLength⟩ := cg.invokeCopy (j := (56 : SiteIndex)) entry checked
    (by simp [callOffsets] : 158 ∈ callOffsets) rfl (-4622) rfl rfl rfl rfl
    gotDst gotSrc gotLen (by decide) (slot_valid entry previousFit) (slot_valid entry fit)
    (slots_disjoint entry previousFit fit (by omega))
    (fun _ own => slot_readable entry previousFit own) (fun _ own => slot_writable entry fit own)
  have cur : u.regs.get? .x24 = some current := by
    rw [copied.registers .x24 rfl]
    simpa [enterCopy,t55,t54,t53,t52,t51,t50,t49,prepared,Gpr.write,writeAdvance,jumpTo,read_put_other] using start.current
  obtain ⟨h,ch⟩ := after.addAt (j := (57 : SiteIndex)) entry .x24 .x24 current (-1)
    (by simpa [prepared,Gpr.read,read_put_other] using cur) rfl rfl
  obtain ⟨back,out⟩ := ch.jumpAt (j := (48 : SiteIndex)) entry (-32) rfl rfl
  have readBack (r : Register) (stays : Discv5.Copy.RISCV64.WritableRegister r = false)
      (pc : r ≠ .PC) (next : r ≠ .nextPC) (x24 : r ≠ .x24) :
      (jumpTo (writeAdvance base 56 u .x24 (current + (-1#12).signExtend 64) (sitePC base 57))
        (sitePC base 48)).regs.get? r = (enterCopy base 158 t55).regs.get? r := by
    simpa [jumpTo,writeAdvance,prepared,Gpr.write,read_put_other,pc,next,x24] using copied.registers r stays
  have prefixRun := (((((a.append b).append c).append d).append e).append f).append g
  refine ⟨_,_,((prefixRun.append call).append h).append back,⟨out,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · exact (copied.keepSpills entry (fun a own => slot_in_table entry fit a own) (start.spills.same rfl)).same rfl
  all_goals try simp [enterCopy,t55,t54,t53,t52,t51,t50,t49,prepared,Gpr.write,writeAdvance,jumpTo,read_put_other,
    copied.registers .x9 rfl,copied.registers .x18 rfl,copied.registers .x19 rfl,copied.registers .x20 rfl,
    copied.registers .x21 rfl,copied.registers .x22 rfl,copied.registers .x23 rfl,
    start.state,start.key,start.keySize,start.value,start.valueSize,start.index,start.count]
  · simpa [jumpTo,writeAdvance,prepared,Gpr.write,read_put_other,read_put,dec_index (by omega : 0 < j)]
      using congrArg some (dec_index (j := j) (by omega))
  · intro k bound
    simpa [view,enterCopy,t55,t54,t53,t52,t51,t50,t49,prepared,Gpr.write,writeAdvance,jumpTo] using copied.writes k bound
  · intro addr away readable
    simpa [enterCopy,t55,t54,t53,t52,t51,t50,t49,prepared,Gpr.write,writeAdvance,jumpTo,slotRegion] using copied.outside addr away readable
  · simp [prefixRun,List.length_append,callLength]

def shiftedByte (p : Placement) (s t : Machine) (i j : Nat) : BitVec 8 :=
  (view p t).byteAt (slotAddress s i + BitVec.ofNat 64 j)

theorem shiftedByte_mem {p : Placement} {s t u : Machine} {i j : Nat}
    (mem : u.mem[(p.physical (slotAddress s i + BitVec.ofNat 64 j)).toNat]? =
      t.mem[(p.physical (slotAddress s i + BitVec.ofNat 64 j)).toNat]?) :
    shiftedByte p s u i j = shiftedByte p s t i j := congrArg (fun x : Option (BitVec 8) => x.getD 0) mem

structure Shifted (p : Placement) (s before after : Machine) (index top : Nat) : Prop where
  slots : ∀ k < 16, ∀ byte < 96, shiftedByte p s after k byte =
    shiftedByte p s before (if index < k ∧ k ≤ top then k-1 else k) byte
  outside : ∀ a, (∀ k, index < k → k ≤ top → ¬(slotRegion s k).Contains a) →
    (Readable s a ∨ Writable s a) → after.mem[(p.physical a).toNat]? = before.mem[(p.physical a).toNat]?

structure ShiftEnd (p : Placement) (initial : Machine) (base : Address) (index : Nat) (s : Machine) : Prop where
  cursor : Cursor p initial base 58 s
  spills : SpillIntact p initial s
  state : s.regs.get? .x9 = some (stateAddress initial)
  key : s.regs.get? .x18 = some (keyLoan initial).base
  keySize : s.regs.get? .x19 = some (BitVec.ofNat 64 (keyLoan initial).size)
  value : s.regs.get? .x20 = some (valueLoan initial).base
  valueSize : s.regs.get? .x21 = some (BitVec.ofNat 64 (valueLoan initial).size)
  index : s.regs.get? .x22 = some (BitVec.ofNat 64 index)
  count : s.regs.get? .x23 = some (mappedBytes (view p initial) (countAddress initial) 8)

private theorem shift_end_count {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (start : ShiftRegisters p s base i i t) :
    ∃ trace u, Replay base (link s) t trace u ∧ ShiftEnd p s base i u ∧ Shifted p s t u i i ∧ trace.length = 1 := by
  let index := BitVec.ofNat 64 i
  have test : (if false then decide (index.toNat < index.toNat) else decide (index.toNat ≤ index.toNat)) = true := by simp
  obtain ⟨run,cursor⟩ := start.cursor.orderAt (j := (58 : SiteIndex)) entry .x22 .x24 index index false true 34
    (by simpa [prepared,Gpr.read,read_put_other] using start.index)
    (by simpa [prepared,Gpr.read,read_put_other] using start.current) rfl test rfl
  refine ⟨_,_,run,⟨cursor,start.spills.same rfl,?_,?_,?_,?_,?_,?_,?_⟩,?_,rfl⟩
  all_goals try simp [jumpTo,read_put_other,start.state,start.key,start.keySize,start.value,start.valueSize,start.index,start.count]
  constructor
  · intro k fit j fj
    rw [if_neg (by omega)]
    rfl
  · intros
    rfl

theorem shift_loop_count {p : Placement} {s t : Machine} {base : Address} {i j : Nat}
    (entry : Entry p s base) (checked : Equal Discv5.Copy.RISCV64.requirements)
    (start : ShiftRegisters p s base i j t) (within : i ≤ j) (fit : j < 16) :
    ∃ trace u, Replay base (link s) t trace u ∧ ShiftEnd p s base i u ∧ Shifted p s t u i j ∧
      trace.length = 684 * (j - i) + 1 := by
  induction j using Nat.strongRecOn generalizing t with
  | ind j ih =>
    by_cases done : j = i
    · subst j
      simpa using shift_end_count entry start
    obtain ⟨headTrace,u,head,again,write,frame,headLength⟩ := shift_step_count entry checked start (by omega) fit
    obtain ⟨tailTrace,v,tail,terminal,shifted,tailLength⟩ := ih (j-1) (by omega) again (by omega) (by omega)
    refine ⟨_,v,head.append tail,terminal,⟨?_,?_⟩,?_⟩
    · intro k fits byte byteFit
      rw [shifted.slots k fits byte byteFit]
      by_cases top : j = k
      · subst k
        rw [if_neg (by omega : ¬(i < j ∧ j ≤ j-1)), if_pos ⟨by omega, Nat.le_refl _⟩]
        exact write byte byteFit
      · have sameIndex : (if i < k ∧ k ≤ j-1 then k-1 else k) =
            (if i < k ∧ k ≤ j then k-1 else k) := by
          by_cases index : i < k ∧ k ≤ j
          · rw [if_pos index, if_pos ⟨index.1, by omega⟩]
          · rw [if_neg index, if_neg (by omega)]
        rw [sameIndex]
        let source := if i < k ∧ k ≤ j then k - 1 else k
        have valid : source < 16 := by dsimp [source]; split <;> omega
        have distinct : j ≠ source := by dsimp [source]; split <;> omega
        apply shiftedByte_mem
        have inside : (slotRegion s source).Contains (slotAddress s source + BitVec.ofNat 64 byte) :=
          offset_in_region (slot_valid entry valid) byteFit
        exact frame _ (fun hit => slots_disjoint entry fit valid distinct _ hit inside)
          (.inl (slot_readable entry valid inside))
    · intro a outside readable
      exact (shifted.outside a (fun k left right => outside k left (by omega)) readable).trans
        (frame a (outside j (by omega) (by omega)) readable)
    · simp only [List.length_append,headLength,tailLength]
      omega

/-- Start the native shift loop after the non-full, non-append decision. -/
theorem shift_from_exit {p : Placement} {initial s : Machine} {base : Address} {i : Nat}
    (entry : Entry p initial base) (checked : Equal Discv5.Copy.RISCV64.requirements)
    (exit : ScanExit p initial base i false s) (space : count p initial < capacity)
    (inside : i < count p initial) :
    ∃ trace u, Replay base (link initial) s trace u ∧ ShiftEnd p initial base i u ∧
      Shifted p initial s u i (count p initial) := by
  obtain ⟨decision,t,route,cursor,keeps,memory⟩ := space_decision entry exit space
  have different : i ≠ count p initial := by omega
  have at47 : Cursor p initial base 47 t := by simpa [different] using cursor
  have countReg : t.regs.get? .x23 = some (BitVec.ofNat 64 (count p initial)) := by
    rw [keeps .x23 (by decide) (by decide) (by decide),exit.length]
    simp [count,BitVec.ofNat_toNat]
  obtain ⟨move,at48⟩ := at47.moveAt (j := (48 : SiteIndex)) entry .x24 .x23
    (BitVec.ofNat 64 (count p initial))
    (by simpa [prepared,Gpr.read,read_put_other] using countReg) rfl rfl
  have spills : SpillIntact p initial t := by
    intro a _
    rw [memory]
  have head : ShiftRegisters p initial base i (count p initial)
      (writeAdvance base 47 t .x24 (BitVec.ofNat 64 (count p initial)) (sitePC base 48)) := by
    refine ⟨at48,spills.same rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals simp [writeAdvance,prepared,Gpr.write,read_put_other,read_put,
      keeps,exit.state,exit.key,exit.keySize,exit.value,exit.valueSize,exit.index,exit.length]
  obtain ⟨loop,u,path,done,shifted,length⟩ := shift_loop_count entry checked head (by omega) (by simpa [capacity] using space)
  refine ⟨_,u,(route.append move).append path,done,⟨?_,?_⟩⟩
  · intro k fit byte byteFit
    rw [shifted.slots k fit byte byteFit]
    apply shiftedByte_mem
    change t.mem[_]? = s.mem[_]?
    rw [memory,exit.memory]
  · intro a away readable
    exact (shifted.outside a away readable).trans (by change t.mem[_]? = s.mem[_]?; rw [memory,exit.memory])

structure UpdateRegisters (p : Placement) (initial : Machine) (base : Address) (i : Nat) (s : Machine) : Prop where
  cursor : Cursor p initial base 60 s
  spills : SpillIntact p initial s
  state : s.regs.get? .x9 = some (stateAddress initial)
  key : s.regs.get? .x18 = some (keyLoan initial).base
  keySize : s.regs.get? .x19 = some (BitVec.ofNat 64 (keyLoan initial).size)
  value : s.regs.get? .x20 = some (valueLoan initial).base
  valueSize : s.regs.get? .x21 = some (BitVec.ofNat 64 (valueLoan initial).size)
  index : s.regs.get? .x22 = some (BitVec.ofNat 64 i)

theorem replacement_ready {p : Placement} {initial s : Machine} {base : Address} {i : Nat}
    (exit : ScanExit p initial base i true s) : UpdateRegisters p initial base i s := by
  refine ⟨by simpa [finalSite] using exit.cursor,?_,exit.state,exit.key,exit.keySize,exit.value,exit.valueSize,exit.index⟩
  intro a _
  rw [exit.memory]

/-- Execute the slot-address calculation common to replacement and insertion. -/
theorem prepare_update {p : Placement} {initial s : Machine} {base : Address} {i : Nat}
    (entry : Entry p initial base) (start : UpdateRegisters p initial base i s) (fit : i < 16) :
    ∃ trace t, Replay base (link initial) s trace t ∧ Cursor p initial base 64 t ∧
      t.mem = s.mem ∧ t.regs.get? .x24 = some (slotAddress initial i) ∧
      (∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x5 → r ≠ .x24 → t.regs.get? r = s.regs.get? r) ∧
      trace.length = 4 := by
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
  refine ⟨_,_,((a.append b).append c).append d,cd,rfl,?_,?_,rfl⟩
  · simp [writeAdvance,prepared,Gpr.write,read_put_other,read_put,slotAddress,tableAddress,entriesOffset,slotSize,Nat.mul_comm]
  · intro r pc next x5 x24
    simp [writeAdvance,prepared,Gpr.write,read_put_other,pc,next,x5,x24]

/-- The two native byte stores install the key and value lengths in the selected slot. -/
theorem write_lengths {p : Placement} {initial s : Machine} {base : Address} {i : Nat}
    (entry : Entry p initial base) (cursor : Cursor p initial base 64 s) (fit : i < 16)
    (slotReg : s.regs.get? .x24 = some (slotAddress initial i))
    (keyReg : s.regs.get? .x19 = some (BitVec.ofNat 64 (keyLoan initial).size))
    (valueReg : s.regs.get? .x21 = some (BitVec.ofNat 64 (valueLoan initial).size)) :
    let first := put (Discv5.StoreBE.RISCV64.patchRAM (prepared base 64 s)
      (p.physical (slotAddress initial i)) (BitVec.ofNat 8 (keyLoan initial).size)) .PC (sitePC base 65)
    let last := put (Discv5.StoreBE.RISCV64.patchRAM (prepared base 65 first)
      (p.physical (slotAddress initial i + 1#64)) (BitVec.ofNat 8 (valueLoan initial).size)) .PC (sitePC base 66)
    ∃ trace, Replay base (link initial) s trace last ∧ Cursor p initial base 66 last ∧ trace.length = 2 := by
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
  refine ⟨[observation s base 64,observation firstRaw base 65],?_,?_,rfl⟩
  · simpa using a.append b
  · simpa using cb

/-- Execute the actual key-copy JAL using the checked linked copy contract. -/
theorem copy_key {p : Placement} {initial s : Machine} {base : Address} {i : Nat}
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
        t.regs.get? r = s.regs.get? r) ∧ trace.length = 7*(keyLoan initial).size + 6 := by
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
  obtain ⟨call,t,run,next,effect,callLength⟩ := cc.invokeCopy (j := (70 : SiteIndex)) entry checked
    (by simp [callOffsets] : 202 ∈ callOffsets) rfl (-4666) rfl rfl rfl rfl dstReg srcReg lenReg
    (by omega) sourceFit slice.1 apart
    (fun _ own => ⟨keyLoan initial,by simp [readRegions],own⟩)
    (fun _ own => slot_writable entry fit (slice.2 _ own))
  refine ⟨_,t,((a.append b).append c).append run,next,?_,?_,?_,?_⟩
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


/-- Execute the actual value-copy JAL using the checked linked copy contract. -/
theorem copy_value {p : Placement} {initial s : Machine} {base : Address} {i : Nat}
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
        t.regs.get? r = s.regs.get? r) ∧ trace.length = 7*(valueLoan initial).size + 6 := by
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
  obtain ⟨call,t,run,next,effect,callLength⟩ := cc.invokeCopy (j := (74 : SiteIndex)) entry checked
    (by simp [callOffsets] : 214 ∈ callOffsets) rfl (-4678) rfl rfl rfl rfl dstReg srcReg lenReg
    (by omega) sourceFit slice.1 apart
    (fun _ own => ⟨valueLoan initial,by simp [readRegions],own⟩)
    (fun _ own => slot_writable entry fit (slice.2 _ own))
  refine ⟨_,t,((a.append b).append c).append run,next,?_,?_,?_,?_⟩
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

/-- Increment and store the entry count after insertion or append. -/
theorem commit_count {p : Placement} {initial s : Machine} {base : Address} {i : Nat}
    (entry : Entry p initial base) (start : ShiftEnd p initial base i s) :
    let current := mappedBytes (view p initial) (countAddress initial) 8
    let next := current + (1#12).signExtend 64
    let incremented := writeAdvance base 58 s .x23 next (sitePC base 59)
    let result := put (Discv5.Bucket.RISCV64.patchWord (prepared base 59 incremented)
      (p.physical (countAddress initial)) next) .PC (sitePC base 60)
    ∃ trace, Replay base (link initial) s trace result ∧ Cursor p initial base 60 result ∧ trace.length = 2 := by
  let current := mappedBytes (view p initial) (countAddress initial) 8
  let next := current + (1#12).signExtend 64
  obtain ⟨a,ca⟩ := start.cursor.addAt (j := (59 : SiteIndex)) entry .x23 .x23 current 1
    (by simpa [prepared,Gpr.read,read_put_other,current] using start.count) rfl rfl
  have owned (k : Nat) (fit : k < 8) : Writable initial (stateAddress initial + (496#12).signExtend 64 + BitVec.ofNat 64 k) := by
    refine ⟨table initial,by simp [writeRegions],?_⟩
    simpa [countAddress,countOffset] using count_inside entry k fit
  have aligned : (stateAddress initial + (496#12).signExtend 64).toNat % 8 = 0 := by
    simpa [countAddress,countOffset] using count_aligned entry
  obtain ⟨b,cb⟩ := ca.storeAt (j := (60 : SiteIndex)) entry .x23 .x9 (stateAddress initial) next 496
    (by simpa [prepared,Gpr.read,Gpr.write,writeAdvance,read_put_other] using start.state)
    (by simp [prepared,Gpr.read,Gpr.write,writeAdvance,read_put_other,read_put,next]) owned aligned rfl rfl
  let incremented := writeAdvance base 58 s .x23 next (sitePC base 59)
  refine ⟨[observation s base 58,observation incremented base 59],?_,?_,rfl⟩
  · simpa [incremented,current,next,countAddress,countOffset] using a.append b
  · simpa [incremented,current,next,countAddress,countOffset] using cb

theorem SpillIntact.patchTableByte {p : Placement} {initial s : Machine} {base addr : Address}
    (entry : Entry p initial base) (spills : SpillIntact p initial s)
    (inside : (table initial).Contains addr) (value : BitVec 8) :
    SpillIntact p initial (Discv5.StoreBE.RISCV64.patchRAM s (p.physical addr) value) := by
  intro a stackInside
  have virtual : a ≠ addr := by
    intro same
    exact entry.stackApart (table initial) (by simp) a stackInside (same ▸ inside)
  have separate := entry.platform.backingSeparate a addr virtual
    ⟨stack initial,by simp [writeRegions],stackInside⟩
    (.inr ⟨table initial,by simp [writeRegions],inside⟩)
  have natApart : (p.physical a).toNat ≠ (p.physical addr).toNat := by
    intro same
    exact separate (BitVec.eq_of_toNat_eq same)
  exact (Discv5.StoreBE.RISCV64.patchRAM_outside s (p.physical addr) value _ natApart).trans (spills a stackInside)

theorem SpillIntact.patchCount {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (spills : SpillIntact p initial s) (value : Address) :
    SpillIntact p initial (Discv5.Bucket.RISCV64.patchWord s (p.physical (countAddress initial)) value) := by
  intro a stackInside
  have writable (k : Nat) (fit : k < 8) : Writable initial (countAddress initial + BitVec.ofNat 64 k) :=
    ⟨table initial,by simp [writeRegions],count_inside entry k fit⟩
  have separate (k : Nat) (fit : k < 8) : p.physical a ≠ p.physical (countAddress initial) + BitVec.ofNat 64 k := by
    rw [← entry.platform.contiguous _ writable (count_aligned entry) k fit]
    apply entry.platform.backingSeparate _ _ ?_ ⟨stack initial,by simp [writeRegions],stackInside⟩ (.inr (writable k fit))
    intro same
    exact entry.stackApart (table initial) (by simp) a stackInside (same ▸ count_inside entry k fit)
  exact (Discv5.Bucket.RISCV64.patch_word_outside (fun k fit => separate k fit)).trans (spills a stackInside)

theorem count_ready {p : Placement} {initial s : Machine} {base : Address} {i : Nat}
    (entry : Entry p initial base) (start : ShiftEnd p initial base i s) :
    ∃ trace t, Replay base (link initial) s trace t ∧ UpdateRegisters p initial base i t ∧
      t.mem = (Discv5.Bucket.RISCV64.patchWord s (p.physical (countAddress initial))
        (mappedBytes (view p initial) (countAddress initial) 8 + 1#64)).mem ∧ trace.length = 2 := by
  let next := mappedBytes (view p initial) (countAddress initial) 8 + (1#12).signExtend 64
  let incremented := writeAdvance base 58 s .x23 next (sitePC base 59)
  let result := put (Discv5.Bucket.RISCV64.patchWord (prepared base 59 incremented)
    (p.physical (countAddress initial)) next) .PC (sitePC base 60)
  obtain ⟨trace,run,cursor,length⟩ := commit_count entry start
  have intact : SpillIntact p initial (prepared base 59 incremented) := start.spills.same rfl
  have saved : SpillIntact p initial result := (intact.patchCount entry next).same rfl
  refine ⟨trace,result,run,⟨cursor,saved,?_,?_,?_,?_,?_,?_⟩,rfl,length⟩
  all_goals simp [result,incremented,next,Discv5.Bucket.RISCV64.word_regs,writeAdvance,prepared,Gpr.write,read_put_other,
    start.state,start.key,start.keySize,start.value,start.valueSize,start.index]

theorem append_from_exit {p : Placement} {initial s : Machine} {base : Address} {i : Nat}
    (entry : Entry p initial base) (exit : ScanExit p initial base i false s)
    (space : count p initial < capacity) (last : i = count p initial) :
    ∃ trace t, Replay base (link initial) s trace t ∧ ShiftEnd p initial base i t ∧ t.mem = s.mem := by
  obtain ⟨trace,t,run,cursor,keeps,memory⟩ := space_decision entry exit space
  have at58 : Cursor p initial base 58 t := by simpa [last] using cursor
  have intact : SpillIntact p initial t := by intro a _; rw [memory]
  refine ⟨trace,t,run,⟨at58,intact,?_,?_,?_,?_,?_,?_,?_⟩,memory.trans exit.memory.symm⟩
  all_goals simp [keeps,exit.state,exit.key,exit.keySize,exit.value,exit.valueSize,exit.index,exit.length]

structure PayloadRegisters (p : Placement) (initial : Machine) (base : Address) (i : Nat) (site : SiteIndex)
    (s : Machine) : Prop where
  cursor : Cursor p initial base site s
  spills : SpillIntact p initial s
  slot : s.regs.get? .x24 = some (slotAddress initial i)
  key : s.regs.get? .x18 = some (keyLoan initial).base
  keySize : s.regs.get? .x19 = some (BitVec.ofNat 64 (keyLoan initial).size)
  value : s.regs.get? .x20 = some (valueLoan initial).base
  valueSize : s.regs.get? .x21 = some (BitVec.ofNat 64 (valueLoan initial).size)

theorem lengths_ready {p : Placement} {initial s : Machine} {base : Address} {i : Nat}
    (entry : Entry p initial base) (start : UpdateRegisters p initial base i s) (fit : i < 16) :
    ∃ trace t, Replay base (link initial) s trace t ∧ PayloadRegisters p initial base i 66 t ∧
      t.mem = (Discv5.StoreBE.RISCV64.patchRAM
        (Discv5.StoreBE.RISCV64.patchRAM s (p.physical (slotAddress initial i)) (BitVec.ofNat 8 (keyLoan initial).size))
        (p.physical (slotAddress initial i + 1#64)) (BitVec.ofNat 8 (valueLoan initial).size)).mem ∧ trace.length = 6 := by
  obtain ⟨head,u,prepare,at64,mem,slot,keeps,headLength⟩ := prepare_update entry start fit
  have key : u.regs.get? .x19 = some (BitVec.ofNat 64 (keyLoan initial).size) := by
    rw [keeps .x19 (by decide) (by decide) (by decide) (by decide)]
    exact start.keySize
  have value : u.regs.get? .x21 = some (BitVec.ofNat 64 (valueLoan initial).size) := by
    rw [keeps .x21 (by decide) (by decide) (by decide) (by decide)]
    exact start.valueSize
  obtain ⟨tail,stores,at66,tailLength⟩ := write_lengths entry at64 fit slot key value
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
  refine ⟨_,last,prepare.append stores,⟨at66,spillLast,?_,?_,?_,?_,?_⟩,?_,?_⟩
  all_goals try simp [last,first,prepared,Discv5.StoreBE.RISCV64.patchRAM,read_put_other,slot,key,value,
    keeps,start.key,start.keySize,start.value,start.valueSize]
  · change (u.mem.insert _ _).insert _ _ = (s.mem.insert _ _).insert _ _
    rw [mem]
  · simp [List.length_append,headLength,tailLength]

theorem SpillIntact.afterTableWrite {p : Placement} {initial before after : Machine} {base : Address}
    {r : Region} (entry : Entry p initial base) (spills : SpillIntact p initial before)
    (contained : ∀ a, r.Contains a → (table initial).Contains a)
    (outside : ∀ a, ¬r.Contains a → (Readable initial a ∨ Writable initial a) →
      after.mem[(p.physical a).toNat]? = before.mem[(p.physical a).toNat]?) :
    SpillIntact p initial after := by
  intro a inStack
  have away : ¬r.Contains a := fun hit => entry.stackApart (table initial) (by simp) a inStack (contained a hit)
  exact (outside a away (.inl ⟨stack initial,by simp [readRegions],inStack⟩)).trans (spills a inStack)

/-- Both linked copies execute and preserve the saved-register spill area. -/
theorem payloads_ready {p : Placement} {initial s : Machine} {base : Address} {i : Nat}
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
      trace.length = 7*((keyLoan initial).size+(valueLoan initial).size)+12 := by
  obtain ⟨head,mid,run,at70,keyWrite,keyFrame,keyRegs,headLength⟩ :=
    copy_key entry checked start.cursor fit start.slot start.key start.keySize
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
  obtain ⟨tail,t,path,at74,valueWrite,valueFrame,valueRegs,tailLength⟩ :=
    copy_value entry checked at70 fit slot value valueSize
  have finalSpills := midSpills.afterTableWrite entry (fun a hit => slot_in_table entry fit a (valueSlice.2 a hit)) valueFrame
  refine ⟨_,mid,t,run.append path,at74,finalSpills,keyWrite,valueWrite,keyFrame,valueFrame,?_⟩
  simp only [List.length_append,headLength,tailLength]
  omega

theorem success_return {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 74 s) (spills : SpillIntact p initial s) :
    ∃ trace t, Replay base (link initial) s trace t ∧ Frame p initial t ∧
      t.regs.get? .PC = some (link initial) ∧ t.regs.get? .x10 = some 0 ∧
      t.regs.get? .x2 = initial.regs.get? .x2 ∧ (∀ i < 13, savedGpr t i = savedGpr initial i) ∧
      t.mem = s.mem ∧ trace.length = 17 := by
  obtain ⟨a,ca⟩ := cursor.addAt (j := (75 : SiteIndex)) entry .x10 .zero 0 0 rfl rfl rfl
  obtain ⟨b,cb⟩ := ca.jumpAt (j := (77 : SiteIndex)) entry 4 rfl rfl
  have intact : SpillIntact p initial _ := spills.same rfl
  obtain ⟨tail,t,ret,frame,pc,result,stack,saved,mem,length⟩ :=
    exit_entry_set_count entry cb.frame (by simpa [sitePC,siteAt] using cb.pc) cb.stack intact
  refine ⟨_,t,(a.append b).append ret,frame,pc,?_,stack,saved,mem,?_⟩
  · rw [result]
    simp [jumpTo,writeAdvance,prepared,Gpr.write,read_put_other,read_put]
  · simp [List.length_append,length]

/-- The common update path reaches the native return with restored callee state. -/
theorem update_success {p : Placement} {initial s : Machine} {base : Address} {i : Nat}
    (entry : Entry p initial base) (checked : Equal Discv5.Copy.RISCV64.requirements)
    (start : UpdateRegisters p initial base i s) (fit : i < 16) :
    ∃ trace stored mid copied t, Replay base (link initial) s trace t ∧ Frame p initial t ∧
      t.regs.get? .PC = some (link initial) ∧ t.regs.get? .x10 = some 0 ∧
      t.regs.get? .x2 = initial.regs.get? .x2 ∧ (∀ i < 13, savedGpr t i = savedGpr initial i) ∧
      stored.mem = (Discv5.StoreBE.RISCV64.patchRAM
        (Discv5.StoreBE.RISCV64.patchRAM s (p.physical (slotAddress initial i)) (BitVec.ofNat 8 (keyLoan initial).size))
        (p.physical (slotAddress initial i + 1#64)) (BitVec.ofNat 8 (valueLoan initial).size)).mem ∧
      (∀ k < (keyLoan initial).size, (view p mid).byteAt (slotAddress initial i + 8#64 + BitVec.ofNat 64 k) =
        (view p stored).byteAt ((keyLoan initial).base + BitVec.ofNat 64 k)) ∧
      (∀ k < (valueLoan initial).size, (view p copied).byteAt (slotAddress initial i + 24#64 + BitVec.ofNat 64 k) =
        (view p mid).byteAt ((valueLoan initial).base + BitVec.ofNat 64 k)) ∧
      (∀ a, ¬(⟨slotAddress initial i + 8#64,(keyLoan initial).size⟩ : Region).Contains a →
        (Readable initial a ∨ Writable initial a) → mid.mem[(p.physical a).toNat]? = stored.mem[(p.physical a).toNat]?) ∧
      (∀ a, ¬(⟨slotAddress initial i + 24#64,(valueLoan initial).size⟩ : Region).Contains a →
        (Readable initial a ∨ Writable initial a) → copied.mem[(p.physical a).toNat]? = mid.mem[(p.physical a).toNat]?) ∧
      t.mem = copied.mem ∧ trace.length = 7*((keyLoan initial).size+(valueLoan initial).size)+35 := by
  obtain ⟨a,stored,prep,ready,stores,la⟩ := lengths_ready entry start fit
  obtain ⟨b,mid,copied,payload,at74,spills,keyWrite,valueWrite,keyFrame,valueFrame,lb⟩ :=
    payloads_ready entry checked ready fit
  obtain ⟨c,t,ret,frame,pc,result,stack,saved,memory,lc⟩ := success_return entry at74 spills
  refine ⟨_,stored,mid,copied,t,(prep.append payload).append ret,frame,pc,result,stack,saved,
    stores,keyWrite,valueWrite,keyFrame,valueFrame,memory,?_⟩
  simp only [List.length_append,la,lb,lc]
  omega

/-- Every non-rejection scan exit has a native success execution to the caller. -/
theorem success_from_exit {p : Placement} {initial s : Machine} {base : Address} {i : Nat} {same : Bool}
    (entry : Entry p initial base) (checked : Equal Discv5.Copy.RISCV64.requirements)
    (exit : ScanExit p initial base i same s) (fit : i < 16) (within : i ≤ count p initial)
    (space : same = false → count p initial < capacity) :
    ∃ trace t, Replay base (link initial) s trace t ∧ Frame p initial t ∧
      t.regs.get? .PC = some (link initial) ∧ t.regs.get? .x10 = some 0 ∧
      t.regs.get? .x2 = initial.regs.get? .x2 ∧ (∀ j < 13, savedGpr t j = savedGpr initial j) := by
  have execute {u : Machine} (ready : UpdateRegisters p initial base i u) :
      ∃ trace t, Replay base (link initial) u trace t ∧ Frame p initial t ∧
        t.regs.get? .PC = some (link initial) ∧ t.regs.get? .x10 = some 0 ∧
        t.regs.get? .x2 = initial.regs.get? .x2 ∧ (∀ j < 13, savedGpr t j = savedGpr initial j) := by
    obtain ⟨trace,stored,mid,copied,t,run,frame,pc,result,stack,saved,_⟩ := update_success entry checked ready fit
    exact ⟨trace,t,run,frame,pc,result,stack,saved⟩
  cases same with
  | true => exact execute (replacement_ready exit)
  | false =>
    have available := space rfl
    have route : ∃ trace t, Replay base (link initial) s trace t ∧ ShiftEnd p initial base i t := by
      by_cases last : i = count p initial
      · obtain ⟨trace,t,run,ready,_⟩ := append_from_exit entry exit available last
        exact ⟨trace,t,run,ready⟩
      · obtain ⟨trace,t,run,ready,_⟩ := shift_from_exit entry checked exit available (by omega)
        exact ⟨trace,t,run,ready⟩
    obtain ⟨a,u,run,at58⟩ := route
    obtain ⟨b,v,increment,ready,_,_⟩ := count_ready entry at58
    obtain ⟨c,t,tail,frame,pc,result,stack,saved⟩ := execute ready
    exact ⟨_,t,(run.append increment).append tail,frame,pc,result,stack,saved⟩

theorem chosen_bound (p : Placement) (s : Machine) :
    insertionIndex (oldEntries p s) (input p s).key ≤ count p s := by
  have fit := insertionIndex_bound (oldEntries p s) (input p s).key
  simpa [oldEntries,entries] using fit

theorem chosen_found {p : Placement} {s : Machine}
    (same : (scan (input p s).key (oldEntries p s)).2 = true) :
    insertionIndex (oldEntries p s) (input p s).key < count p s := by
  have found := (scan_same (input p s).key (oldEntries p s)).mp same
  rw [scan_index] at found
  apply Classical.byContradiction
  intro no
  have length : (oldEntries p s).length = count p s := by simp [oldEntries,entries]
  have empty : (oldEntries p s)[insertionIndex (oldEntries p s) (input p s).key]? = none :=
    List.getElem?_eq_none (by omega)
  rw [empty] at found
  contradiction

/-- All valid inputs have a completed native execution with the correct status and ABI restoration. -/
theorem completed_from_entry {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (checked : Equal Discv5.Copy.RISCV64.requirements) :
    ∃ trace t, Completed base s t trace ∧ Frame p s t ∧
      t.regs.get? .x10 = some (if (scan (input p s).key (oldEntries p s)).2 || decide (count p s < capacity) then 0 else 1) ∧
      t.regs.get? .x2 = s.regs.get? .x2 ∧ (∀ i < 13, savedGpr t i = savedGpr s i) := by
  by_cases same : (scan (input p s).key (oldEntries p s)).2 = true
  · obtain ⟨first,u,run,exit⟩ := scan_from_entry entry
    have fit : insertionIndex (oldEntries p s) (input p s).key < 16 := by
      have h := chosen_found same
      have bound := entry.countBound
      simp [capacity] at bound
      omega
    obtain ⟨last,t,tail,frame,pc,result,sp,saved⟩ :=
      success_from_exit entry checked exit fit (chosen_bound p s) (by simp [same])
    refine ⟨_,t,⟨run.append tail,pc⟩,frame,?_,sp,saved⟩
    simpa [same] using result
  · have missing : (scan (input p s).key (oldEntries p s)).2 = false := by cases h : (scan (input p s).key (oldEntries p s)).2 <;> simp_all
    by_cases room : count p s < capacity
    · obtain ⟨first,u,run,exit⟩ := scan_from_entry entry
      have fit : insertionIndex (oldEntries p s) (input p s).key < 16 := by
        have h := chosen_bound p s
        simp [capacity] at room
        omega
      obtain ⟨last,t,tail,frame,pc,result,sp,saved⟩ :=
        success_from_exit entry checked exit fit (chosen_bound p s) (by intro _; exact room)
      refine ⟨_,t,⟨run.append tail,pc⟩,frame,?_,sp,saved⟩
      simpa [missing,room] using result
    · have full : count p s = capacity := by have h := entry.countBound; omega
      obtain ⟨trace,t,run,frame,result,sp,saved,_⟩ := full_from_entry entry full missing
      refine ⟨trace,t,run,frame,?_,sp,saved⟩
      simpa [missing,room] using result

/-- Every arbitrary fetched prefix extends to the same completed native run. -/
theorem native_from_entry {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (checked : Equal Discv5.Copy.RISCV64.requirements) :
    ∃ n t, NativeRun (link s) s n t ∧ t.regs.get? .PC = some (link s) ∧
      (∀ m u, NativeRun (link s) s m u → ∃ k, NativeRun (link s) u k t ∧ m+k=n) ∧
      (∀ m u, NativeRun (link s) s m u → m < n → ∃ v, NativeStep u v) := by
  obtain ⟨trace,t,done,_,_,_,_⟩ := completed_from_entry entry checked
  have run := completed_native entry done
  exact ⟨trace.length,t,run,done.2,fun _ _ pfx => run.extension pfx done.2,
    fun _ _ pfx shorter => run.progress pfx done.2 shorter⟩

end Discv5.EntrySet.RISCV64
