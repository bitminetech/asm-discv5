import Proofs.Discv5EntrySetRISCV64ComparePublic
import Proofs.Discv5EntrySetRISCV64ProbeCount

namespace Discv5.EntrySet.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.CandidateFind.RISCV64 (lowProduct)
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

theorem plain_probe_event (s t : Machine) (base : Address) (i : SiteIndex)
    (member : i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 27 ∨ i = 28) :
    observation s base i = observation t base i := by
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

def probeSetupTrace (s : Machine) (base : Address) : List Access :=
  [observation s base 21,observation s base 22,observation s base 23,observation s base 24,observation s base 25]

def slotLengthEvent (s : Machine) (base : Address) (i : Nat) : Access :=
  ⟨sitePC base 26,Discv5.LogDistance.RISCV64.granulesAt (sitePC base 26) (siteAt 26).encoding,
    some (slotAddress s i,1),none⟩

private theorem public_scale_product (i : Nat) (bound : i < 16) :
    mult_to_bits_half lowProduct.signed_rs1 lowProduct.signed_rs2 (BitVec.ofNat 64 i) 96#64 lowProduct.result_part =
      BitVec.ofNat 64 (i * 96) := by
  have finite : ∀ j : Fin 16,
      mult_to_bits_half lowProduct.signed_rs1 lowProduct.signed_rs2 (BitVec.ofNat 64 j.val)
        96#64 lowProduct.result_part = BitVec.ofNat 64 (j.val * 96) := by decide +kernel
  exact finite ⟨i, bound⟩

theorem public_prepare_probe {p : Placement} {initial s : Machine} {base : Address} {i : Nat}
    (entry : Entry p initial base) (head : ScanHead p initial base i s) (more : i < count p initial) :
    ∃ trace t, Replay base (link initial) s trace t ∧ trace.length = 5 ∧ trace = probeSetupTrace initial base ∧ Probe p initial base i t := by
  have bounded : i < 16 := by have h := entry.countBound; simp [capacity] at h; omega
  obtain ⟨branch, c⟩ := scan_more entry head more
  obtain ⟨a, ca⟩ := c.addAt (j := (23 : SiteIndex)) entry .x5 .zero 0 96 rfl rfl rfl
  obtain ⟨b, cb⟩ := ca.multiplyAt (j := (24 : SiteIndex)) entry .x5 .x22 .x5
    (BitVec.ofNat 64 i) 96
    (by simpa [prepared,writeAdvance,jumpTo,Gpr.read,Gpr.write,read_put_other] using head.index)
    (by simp [prepared,writeAdvance,jumpTo,Gpr.read,Gpr.write,read_put_other,read_put]) rfl rfl
  obtain ⟨d, cd⟩ := cb.addAt (j := (25 : SiteIndex)) entry .x6 .x9 (stateAddress initial) 504
    (by simpa [prepared,writeAdvance,jumpTo,Gpr.read,Gpr.write,read_put_other] using head.state) rfl rfl
  obtain ⟨e, ce⟩ := cd.sumAt (j := (26 : SiteIndex)) entry .x6 .x6 .x5
    (stateAddress initial + 504#64) (BitVec.ofNat 64 (i * 96))
    (by simp [prepared,writeAdvance,jumpTo,Gpr.read,Gpr.write,read_put_other,read_put])
    (by simp [prepared,writeAdvance,jumpTo,Gpr.read,Gpr.write,read_put_other,read_put,public_scale_product i bounded]) rfl rfl
  refine ⟨_,_,(((branch.append a).append b).append d).append e,by rfl,by simp only [probeSetupTrace,List.append_assoc,List.cons_append,List.nil_append,List.singleton_append]; congr 1 <;> first | exact plain_probe_event _ _ base 21 (by decide) | exact plain_probe_event _ _ base 22 (by decide) | exact plain_probe_event _ _ base 23 (by decide) | exact plain_probe_event _ _ base 24 (by decide) | exact plain_probe_event _ _ base 25 (by decide),ce,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try simp [prepared,writeAdvance,jumpTo,Gpr.read,Gpr.write,read_put_other,read_put,
    head.index,head.length,head.state,head.key,head.keySize,head.value,head.valueSize,
    public_scale_product i bounded,slotAddress,tableAddress,entriesOffset,slotSize,Nat.mul_comm]
  all_goals try exact head.memory
  intro addr readable away
  exact head.unchanged addr readable away

theorem public_probe_key_length {p : Placement} {initial s : Machine} {base : Address} {i : Nat}
    (entry : Entry p initial base) (probe : Probe p initial base i s) (bound : i < 16) :
    ∃ trace t, Replay base (link initial) s trace t ∧ trace.length = 1 ∧ trace = [slotLengthEvent initial base i] ∧ Cursor p initial base 27 t ∧
      t.regs.get? .x7 = some (((view p initial).byteAt (slotAddress initial i)).zeroExtend 64) ∧
      t.regs.get? .x6 = some (slotAddress initial i) ∧
      t.regs.get? .x22 = some (BitVec.ofNat 64 i) ∧
      t.regs.get? .x23 = some (mappedBytes (view p initial) (countAddress initial) 8) ∧
      t.regs.get? .x9 = some (stateAddress initial) ∧
      t.regs.get? .x18 = some (keyLoan initial).base ∧
      t.regs.get? .x19 = some (BitVec.ofNat 64 (keyLoan initial).size) ∧
      t.regs.get? .x20 = some (valueLoan initial).base ∧
      t.regs.get? .x21 = some (BitVec.ofNat 64 (valueLoan initial).size) ∧
      t.mem = (spillMemory p initial 13).mem ∧
      (∀ a, Readable initial a → ¬(stack initial).Contains a →
        (view p t).byteAt a = (view p initial).byteAt a) := by
  have inside := slot_inside entry bound
  have readable : Readable initial (slotAddress initial i) := ⟨table initial, by simp [readRegions], inside⟩
  have away : ¬(stack initial).Contains (slotAddress initial i) := by
    intro hit
    exact entry.stackApart (table initial) (by simp) _ hit inside
  have same := probe.unchanged _ readable away
  obtain ⟨run, cursor⟩ := probe.cursor.byteAt (j := (27 : SiteIndex)) entry .x6 .x7
    (slotAddress initial i) 0
    (by simpa [prepared,Gpr.read,read_put_other] using probe.slot)
    (by simpa using readable) rfl rfl
  refine ⟨_,_,run,by rfl,by
    congr 1
    change Access.mk _ _ (some (((s.regs.get? .x6).getD 0) + (0#12).signExtend 64,1)) none = _
    simp [probe.slot,slotLengthEvent],cursor,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [prepared,writeAdvance,Gpr.write,read_put_other,read_put,same] using congrArg (fun v => some (v.zeroExtend 64)) same
  · simpa [prepared,writeAdvance,Gpr.write,read_put_other] using probe.slot
  all_goals try simp [prepared,writeAdvance,Gpr.write,read_put_other,read_put,probe.index,probe.length,
    probe.state,probe.key,probe.keySize,probe.value,probe.valueSize]
  all_goals try exact probe.memory
  intro addr r a
  exact probe.unchanged addr r a
theorem public_compare_start {p : Placement} {initial s : Machine} {base : Address} {i : Nat}
    (entry : Entry p initial base) (probe : Probe p initial base i s) (bound : i < 16) :
    ∃ trace t, Replay base (link initial) s trace t ∧ trace.length = 3 ∧ trace = [slotLengthEvent initial base i,observation initial base 27,observation initial base 28] ∧ CompareHead p initial base i 0 t := by
  obtain ⟨trace,u,run,len,shape,c,r7,r6,r22,r23,r9,r18,r19,r20,r21,memory,preserved⟩ := public_probe_key_length entry probe bound
  obtain ⟨a, ca⟩ := c.addAt (j := (28 : SiteIndex)) entry .x28 .x6 (slotAddress initial i) 8
    (by simpa [prepared,Gpr.read,read_put_other] using r6) rfl rfl
  obtain ⟨b, cb⟩ := ca.addAt (j := (29 : SiteIndex)) entry .x29 .zero 0 0 rfl rfl rfl
  refine ⟨_,_,(run.append a).append b,by simpa [List.length_append,len],by simp only [shape,List.append_assoc,List.cons_append,List.nil_append,List.singleton_append]; congr 1 <;> first | exact plain_probe_event _ _ base 27 (by decide) | exact plain_probe_event _ _ base 28 (by decide),cb,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put,
    r7,r6,r22,r23,r9,r18,r19,r20,r21]
  all_goals try exact memory
  intro addr read away
  exact preserved addr read away


theorem public_compare_slot {p : Placement} {initial s : Machine} {base : Address} {i : Nat}
    (entry : Entry p initial base) (head : ScanHead p initial base i s)
    (inside : i < count p initial) :
    ∃ trace t, Replay base (link initial) s trace t ∧ trace.length ≤ 178 ∧ trace = (probeSetupTrace initial base ++ [slotLengthEvent initial base i,observation initial base 27,observation initial base 28]) ++ comparisonTrace p initial base i 0 ((keyLoan initial).size+1) ∧
      CompareExit p initial base i (keyScan (readSlot p initial initial i).key (input p initial).key) t := by
  have bound : i < 16 := by have h := entry.countBound; simp [capacity] at h; omega
  obtain ⟨first,u,run,lenFirst,firstShape,probe⟩ := public_prepare_probe entry head inside
  obtain ⟨middle,v,follow,lenMiddle,middleShape,ready⟩ := public_compare_start entry probe bound
  let left := (readSlot p initial initial i).key
  let right := (input p initial).key
  have leftLength : left.length = ((view p initial).byteAt (slotAddress initial i)).toNat := by
    simp [left,readSlot,bytes,slotByte]
  have rightLength : right.length = (keyLoan initial).size := by simp [right,input,bytes]
  have leftByte (k : Nat) (fit : k < left.length) : left[k].toBitVec =
      (view p initial).byteAt (slotAddress initial i + 8#64 + BitVec.ofNat 64 k) := by
    simp [left,readSlot,bytes,keyOffset]
  have rightByte (k : Nat) (fit : k < right.length) : right[k].toBitVec =
      (view p initial).byteAt ((keyLoan initial).base + BitVec.ofNat 64 k) := by
    simp [right,input,bytes]
  let fuel := (keyLoan initial).size + 1
  obtain ⟨last,t,finish,lenLast,lastShape,exit⟩ := public_compare_loop entry ready bound (by omega) fuel (by simp [fuel])
  have correct := comparison_reference (i := i) (j := 0) (fuel := fuel) left right leftLength rightLength
    leftByte rightByte (by omega) (by omega) (by simp [fuel,rightLength])
  simp only [List.drop_zero] at correct
  rw [correct] at exit
  have keyBound := entry.keySize.2
  simp [keyCapacity] at keyBound
  exact ⟨_,t,(run.append follow).append finish,by simp only [List.length_append]; simp [fuel] at lenLast; omega,by simp [firstShape,middleShape,lastShape,fuel],exit⟩

end Discv5.EntrySet.RISCV64
