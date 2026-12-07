import Proofs.Discv5ENRTextDecodeRISCV64Reference
import Proofs.Discv5ENRTextDecodeRISCV64Effects
import Proofs.Discv5ENRTextDecodeRISCV64Failure

noncomputable section

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Bucket.RISCV64 (stackPointer)

def firstScan (p : Placement) (s : Machine) (base input output : Address) :=
  linear (checkedBody p (spilled p s base 13) base input output) .x6 0 (base+114#64)

def bodyAddress (p : Placement) (s : Machine) (base input output : Address) :=
  inputAddress p (spilled p s base 13) base input output + 4#64

/-- Path-specific ordinary RAM and instruction fetch grants for functional replay.
The grants are quantified only at the executed stages. The independent ABI and
platform conditions needed to derive these grants are a separate obligation. -/
structure FunctionalGrant (p : Placement) (s : Machine) (base input output link capacity : Address)
    (bytes : List (BitVec 8)) : Prop where
  prologue : PrologueGrant p s base
  front : FrontGrant p (spilled p s base 13) base input output
  snapshot : TextSnapshot p (spilled p s base 13) base input output bytes
  inputSize : bytes.length < 2^62
  scan : inputValid p (spilled p s base 13) base input output →
    ValidationScanGrant p base (BitVec.ofNat 64 (bytes.drop 4).length) (bodyAddress p s base input output)
      (firstScan p s base input output) 0 (bytes.drop 4)
  capacityCount : ∀ n t, RunsFor base n s t → t.regs.get? .PC = some (base+174#64) →
    CapacityCountGrant p t base (BitVec.ofNat 64 (bytes.drop 4).length)
  capacityLease : ∀ n t, RunsFor base n s t → t.regs.get? .PC = some (base+186#64) →
    CapacityGrant p t base output capacity
  start : ∀ n t, RunsFor base n s t → t.regs.get? .PC = some (base+202#64) →
    DecodeStartGrant p t base output
  decode : ∀ n t digits, RunsFor base n s t → t.regs.get? .PC = some (base+212#64) →
    (bytes.drop 4).mapM alphabet = some digits →
    DecodeStreamGrant p base t (BitVec.ofNat 64 (bytes.drop 4).length) (bodyAddress p s base input output)
      0 (output+24#64) 0 digits
  publish : ∀ n t digits, RunsFor base n s t → t.regs.get? .PC = some (base+306#64) →
    GPR.x20.get t = some (output+24#64 + BitVec.ofNat 64 (groups digits).length) →
    PublishGrant p t base output (output+24#64 + BitVec.ofNat 64 (groups digits).length)
  stackDisjoint : ∀ a, StackByte p s a →
    (∀ i < 8, a ≠ p.physical (output+8#64) + BitVec.ofNat 64 i) ∧
    (∀ i < 8, a ≠ p.physical (output+16#64) + BitVec.ofNat 64 i) ∧
    (∀ i, 24 + i < capacity.toNat → a ≠ p.physical (output+24#64 + BitVec.ofNat 64 i))
  finish : ∀ n t, RunsFor base n s t → t.regs.get? .PC = some (base+326#64) →
    StackIntact p s t base → ReturnGrant p s t base link

private theorem capacity_count_state (s : Machine) (base length : Address) :
    let final := afterCapacityStatus s base length
    final.regs.get? .PC = some (base+186#64) ∧
      GPR.x5.get final = some (decodedCount length) ∧ final.regs.get? .x10 = some 1 ∧ final.mem = s.mem := by
  intro final
  have t := linear_get_same (afterCapacityMultiply s base length) .x5 (decodedCount length) (base+184#64) (by decide)
  have v := linear_get_other (afterCapacityCount s base length) .x10 .x5 1 (base+186#64) (by decide)
  have m0 := linear_memory s .x5 3 (base+176#64)
  have m1 := linear_memory (afterCapacityLiteral s base) .x5 (length*3#64) (base+180#64)
  have m2 := linear_memory (afterCapacityMultiply s base length) .x5 (decodedCount length) (base+184#64)
  have m3 := linear_memory (afterCapacityCount s base length) .x10 1 (base+186#64)
  exact ⟨read_put _ _ _,v.trans t,
    linear_get_same (afterCapacityCount s base length) .x10 1 (base+186#64) (by decide),
    m3.trans (m2.trans (m1.trans m0))⟩

private theorem decode_start_state (s : Machine) (base output : Address) :
    (decodeStarted s base output).regs.get? .PC = some (base+212#64) ∧
      (decodeStarted s base output).mem = s.mem := by
  have m0 := linear_memory s .x10 5 (base+204#64)
  have m1 := linear_memory (defaultDecodeStatus s base) .x20 (output+24#64) (base+208#64)
  have m2 := linear_memory (initialOutput s base output) .x21 0 (base+210#64)
  have m3 := linear_memory (initialAccumulator s base output) .x22 0 (base+212#64)
  exact ⟨read_put _ _ _,m3.trans (m2.trans (m1.trans m0))⟩

set_option maxHeartbeats 850000 in
theorem replay_reference {p : Placement} {s : Machine} {base input output link capacity : Address}
    {bytes : List (BitVec 8)} (h : FunctionalGrant p s base input output link capacity bytes) :
    let result := reference bytes capacity.toNat
    ∃ steps ≤ 44 * bytes.length + 80, ∃ final, RunsFor base steps s final ∧
      final.regs.get? .PC = some link ∧ final.regs.get? .x2 = some (stackPointer s) ∧
      final.regs.get? .x10 = some result.status ∧
      final.mem = callerMemory p (spilled p s base 13).mem output result ∧ SavedPreserved s final := by
  intro result
  classical
  have first := prologue h.prologue
  obtain ⟨n,nBound,front,frontRun,frontMem,frontStatus,_,frontPC,_⟩ := input_front h.front
  have entered := first.trans frontRun
  by_cases invalid : ¬ inputValid p (spilled p s base 13) base input output
  · rw [if_neg invalid] at frontPC
    have retGrant := h.finish _ _ entered frontPC (unchanged_memory_preserves_spill frontMem)
    have out := call_epilogue retGrant
    have expected : result = .invalidText := by
      unfold result reference
      rw [payload_invalid h.snapshot invalid]
    exact ⟨14+n+15,by omega,_,entered.trans out.1,out.2.1,out.2.2.1,
      by rw [expected]; exact out.2.2.2.1.trans frontStatus,
      by rw [expected]; exact out.2.2.2.2.trans frontMem,
      fun i fit => returned_saved i fit (retGrant.knownSaved i fit)⟩
  have valid : inputValid p (spilled p s base 13) base input output := Classical.not_not.mp invalid
  rw [if_pos valid] at frontPC
  have state : front = firstScan p s base input output := frontPC
  let body := bytes.drop 4
  have bodySize : body.length ≤ bytes.length := by unfold body; rw [List.length_drop]; omega
  have fit : body.length < 2^62 := Nat.lt_of_le_of_lt bodySize h.inputSize
  have referenceBody : payload bytes = body.mapM alphabet := payload_valid h.snapshot valid
  cases alphabetResult : body.mapM alphabet with
  | none =>
    have start : ValidationScanGrant p base (BitVec.ofNat 64 body.length) (bodyAddress p s base input output)
        front 0 body := state.symm ▸ h.scan valid
    obtain ⟨steps,bound,final,run,ret,sp,code,mem,saved⟩ := finish_invalid_alphabet start alphabetResult frontStatus
      (fun t k r atPC mem => h.finish _ _ (entered.trans r) atPC
        (unchanged_memory_preserves_spill (mem.trans frontMem)))
    have expected : result = .invalidText := by
      unfold result reference
      rw [referenceBody,alphabetResult]
    exact ⟨14+n+steps,by omega,_,entered.trans run,ret,sp,
      by rw [expected]; exact code,by rw [expected]; exact mem.trans frontMem,saved⟩
  | some digits =>
    have start : ValidationScanGrant p base (BitVec.ofNat 64 body.length) (bodyAddress p s base input output)
        front 0 body := state.symm ▸ h.scan valid
    obtain ⟨v,vBound,checked,scan,scanMem,_,scanPC⟩ := validation_scan start
    rw [alphabetResult] at scanPC
    have scanDone : checked.regs.get? .PC = some (base+174#64) := scanPC
    have untilCount := entered.trans scan
    let length := BitVec.ofNat 64 body.length
    let counted := afterCapacityStatus checked base length
    have count := capacity_count (h.capacityCount _ _ untilCount scanDone)
    have ⟨countPC,countReg,countStatus,countMem⟩ := capacity_count_state checked base length
    have untilCapacity := untilCount.trans count
    have cap := h.capacityLease _ _ untilCapacity countPC
    have digitsSize : digits.length = body.length := map_alphabet_length alphabetResult
    have nBytes : (decodedCount length).toNat = (groups digits).length := by
      have len : length.toNat = body.length := by
        unfold length
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      rw [decoded_count_value length (by rw [len]; exact fit),len,groups_length,digitsSize]
    by_cases short : capacity.toNat < 24 + (groups digits).length
    · obtain ⟨steps,bound,final,run,ret,sp,code,mem,saved⟩ :=
        finish_small_buffer cap countReg (by rw [nBytes]; exact short) countStatus
          (fun atPC memory => by
            obtain ⟨⟨k,_,r⟩,_,_⟩ := capacity_test cap countReg
            exact h.finish _ _ (untilCapacity.trans r) atPC (unchanged_memory_preserves_spill
              (memory.trans (countMem.trans (scanMem.trans frontMem)))) )
      have expected : result = .smallBuffer := by
        unfold result reference
        rw [referenceBody,alphabetResult]
        dsimp only
        rw [if_neg (show ¬ 24 + (groups digits).length ≤ capacity.toNat by omega)]
      exact ⟨14+n+v+4+steps,by omega,_,untilCapacity.trans run,ret,sp,
        by rw [expected]; exact code,by rw [expected]; exact mem.trans (countMem.trans (scanMem.trans frontMem)),saved⟩
    · let ready := capacityFinal counted base capacity (decodedCount length)
      obtain ⟨⟨k,kBound,room⟩,roomMem,roomPC⟩ := capacity_test cap countReg
      rw [if_neg (show ¬ capacity.toNat < 24 + (decodedCount length).toNat by rw [nBytes]; exact short)] at roomPC
      have untilReady := untilCapacity.trans room
      have launch := decode_start (h.start _ _ untilReady roomPC)
      have ⟨startPC,startMem⟩ := decode_start_state ready base output
      have untilDecode := untilReady.trans launch
      have decodeGrant := h.decode _ _ digits untilDecode startPC alphabetResult
      obtain ⟨steps,bound,final,run,ret,sp,code,mem,saved⟩ :=
        decode_success_suffix decodeGrant
          (fun t m r atPC out => h.publish _ t digits (untilDecode.trans r) atPC out)
          (fun t m r atPC out data => by
            let endPointer := output+24#64 + BitVec.ofNat 64 (groups digits).length
            have pub := metadata_publish (h.publish _ t digits (untilDecode.trans r) atPC out)
            have bodyMemory : (decodeStarted ready base output).mem = (spilled p s base 13).mem :=
              startMem.trans (roomMem.trans (countMem.trans (scanMem.trans frontMem)))
            have pubMemory := publication_memory p t base output endPointer
            have delta : endPointer-(output+24#64) = BitVec.ofNat 64 (groups digits).length := by
              unfold endPointer
              rw [BitVec.add_comm (output+24#64),BitVec.add_sub_cancel]
            have mem : (metadataPublished p t base output endPointer).mem =
                callerMemory p (spilled p s base 13).mem output (.decoded (groups digits)) := by
              rw [pubMemory,delta,data,bodyMemory]
              rfl
            have intact := disjoint_output_preserves_spill (base:=base) mem (by
              intro a stack access
              obtain ⟨low,high,body⟩ := h.stackDisjoint a stack
              rcases access with ⟨i,hi,key⟩ | ⟨i,hi,key⟩ | ⟨i,hi,key⟩
              · exact low i hi key
              · exact high i hi key
              · exact body i (by omega) key)
            exact h.finish _ _ ((untilDecode.trans r).trans pub) (read_put _ _ _) intact)
      have expected : result = .decoded (groups digits) := by
        unfold result reference
        rw [referenceBody,alphabetResult]
        dsimp only
        rw [if_pos (show 24 + (groups digits).length ≤ capacity.toNat by omega)]
      exact ⟨14+n+v+4+k+4+steps,by omega,_,untilDecode.trans run,ret,sp,
        by rw [expected]; exact code,by
          rw [expected]
          unfold callerMemory
          rw [mem,startMem,roomMem,countMem,scanMem,frontMem],saved⟩

end Discv5.ENRTextDecode.RISCV64
