import ImportedProofs.Discv5SendWhoareyouARM64.Prefix

namespace Discv5.SendWhoareyou.ARM64

open Arm64
open Crypto.Baseline (Region CallAccess)
open Crypto.AES128CTR.ARM64
open Crypto.ARM64.Imported (caller_region_contains_offset observedAccessEvent)
open Crypto.HMACSHA256 (stackRegion stackRegion_slice stackRegion_valid regionSlice regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Discv5.Copy.ARM64 (Within readBytes continuation)

set_option maxRecDepth 8192

structure MaskExit (s after : State) (challenge : Challenge) : Prop where
  pc : after.pc = s.pc + 128#64
  sp : after.sp = s.sp - 96#64
  running : after.status = .Running
  slotPtr : after.readReg64 .x19 = s.readReg64 .x1
  maskPtr : after.readReg64 .x21 = maskOutput (s.readReg64 .x0)
  scratchPtr : after.readReg64 .x28 = s.readReg64 .x0
  output : readBytes after.mem (after.readReg64 .x21 + 24#64) 47 =
    challenge.maskedHeader.data.toList.map UInt8.toBitVec
  preserved : ∀ p, ¬ (stack s).Contains p → ¬ (scratch s).Contains p → after.mem.cells p = s.mem.cells p
  scratchPrefix : ∀ p, Within (s.readReg64 .x0) 24 p → after.mem.cells p = s.mem.cells p
  readable : ∀ p n, s.mem.canRead p n = true → after.mem.canRead p n = true
  writable : ∀ p n, after.mem.canWrite p n = s.mem.canWrite p n
  frame : ∀ p, Within (s.sp - 96#64) 96 p → after.mem.cells p =
    (Crypto.HMACSHA256.ARM64.frameMem s 96#64).cells p

private theorem slice_offset (s : State) (p : Address) (loan : StackLoan s)
    (bottom : (regionSlice (stack s) 0 1424).Contains p)
    (top : Within (s.sp - 96#64) 96 p) : False := by
  have valid : (stack s).Valid := stackRegion_valid _ _ loan.available
  have overlap := Crypto.HMACSHA256.regionSlices_disjoint (stack s) 0 1424 1424 96 valid
    (by decide) (by change 1424 + 96 ≤ 1520; decide)
  apply overlap p
  have frame : (stackRegion s.sp 96).Valid := stackRegion_valid _ _ (by have := loan.available; omega)
  have topSpan := (contains_iff_within _ frame p).mpr top
  have eq : regionSlice (stack s) 1424 96 = stackRegion s.sp 96 := stackRegion_slice s.sp 1520 1424 96 (by decide)
  exact ⟨bottom, eq.symm ▸ topSpan⟩

theorem masked_exit {initial before : State} {ctr : Address} {challenge : Challenge} {mask : MaskEntry ctr}
    (args : HeaderArguments initial before) (stackLoan : StackLoan initial) (scratchLoan : ScratchLoan initial)
    (scratchStack : (scratch initial).Disjoint (stack initial))
    (call : mask.cpu = called (maskPrepared before) (CtrRoutine.wrapper.address ctr))
    (ready : MaskPrepared mask challenge) :
    ∃ after events, CtrNativeRun ctr mask.cpu events after ∧ MaskExit initial after challenge ∧
      events.length ≤ wrapperSuccessBudget 47 ∧
      ∀ event ∈ events, CallAccess mask.scope (observedAccessEvent event) := by
  obtain ⟨after, events, ran, abi, budget, access, _, data, memFrame⟩ := ready.serial
  have arguments := mask_args before (CtrRoutine.wrapper.address ctr)
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ at arguments
  obtain ⟨_, _, sp, mem, ret, _, _, _, outArg⟩ := arguments
  have reg (i : Fin 12) (general : 2 ≤ i.val) :
      after.readReg64 (savedRegister i.val) = before.readReg64 (savedRegister i.val) := by
    rw [abi.saved i, call]
    obtain ⟨i, h⟩ := i
    interval_cases i <;> rfl
  have rootSP : mask.cpu.sp = initial.sp - 96#64 := call ▸ (sp.trans args.sp)
  have accessMemory : mask.cpu.mem = before.mem := call ▸ mem
  have written : (wrapperWritten mask.cpu) =
      regionSlice (scratch initial) 11104 63 := by
    have count : inputCount mask.cpu = 47#64 := by
      rw [inputCount, mask.inputEncoding.count, ready.input]
      change BitVec.ofNat 64 challenge.headerBytes.toArray.size = _
      rw [List.size_toArray, header_size]
    have outPtr : mask.cpu.readReg64 .x3 = maskOutput (initial.readReg64 .x0) := by
      rw [call, outArg, args.outputPtr]
    rw [wrapperWritten, count, outPtr]
    simp only [maskOutput, maskInput, BitVec.add_assoc]
    rfl
  have localStack : wrapperStackRegion mask.cpu = regionSlice (stack initial) 0 1424 := by
    unfold wrapperStackRegion stack
    change (⟨mask.cpu.sp - 1424#64, 1424⟩ : Region) = _
    rw [rootSP, BitVec.sub_sub, stackRegion_slice initial.sp 1520 0 1424 (by decide)]
    rfl
  have anyInStack (p) (pIn : (wrapperStackRegion mask.cpu).Contains p) : (stack initial).Contains p := by
    rw [localStack] at pIn
    exact regionSlice_inside _ _ _ (stackRegion_valid _ _ stackLoan.available) (by change 0 + 1424 ≤ 1520; decide) p pIn
  have anyInScratch (p) (pIn : (wrapperWritten mask.cpu).Contains p) : (scratch initial).Contains p := by
    rw [written] at pIn
    exact regionSlice_inside _ _ _ scratchLoan.valid (by change 11104 + 63 ≤ 65536; decide) p pIn
  have keyReg : after.readReg64 .x19 = initial.readReg64 .x1 := (reg 2 (by decide)).trans args.slotPtr
  have maskReg : after.readReg64 .x21 = before.readReg64 .x21 := reg 4 (by decide)
  have scratchReg : after.readReg64 .x28 = initial.readReg64 .x0 := (reg 11 (by decide)).trans args.scratchPtr
  have pc : after.pc = initial.pc + 128#64 := by
    rw [abi.pc, call]
    change continuation (called (maskPrepared before) (CtrRoutine.wrapper.address ctr)) = _
    rw [ret, args.pc, BitVec.add_assoc]
    rfl
  refine ⟨after, events, ran, ⟨pc, abi.stack.trans rootSP, abi.running, keyReg, maskReg.trans args.outputPtr,
    scratchReg, ?_, ?_, ?_, ?_, ?_, ?_⟩, budget, access⟩
  · rw [← maskReg] at outArg
    have ptr : mask.cpu.readReg64 .x3 = after.readReg64 .x21 := by rw [call, outArg]
    rw [ptr] at data
    exact encoded_maskOutput _ _ _ data
  · intro p offStack offScratch
    have a := memFrame p (fun h => offStack (anyInStack p h)) (fun h => offScratch (anyInScratch p h))
    rw [accessMemory] at a
    exact a.trans ((args.untouched p (fun h => offScratch (in_header_copy _ scratchLoan p h))).trans
      (outside_prepared _ stackLoan scratchLoan p offStack offScratch))
  · intro p prefixBytes
    have toScratch : (scratch initial).Contains p := by
      apply scratch_span initial scratchLoan (offset := 0) (width := 24) (by decide) p
      simpa only [BitVec.add_zero] using prefixBytes
    have offStack : ¬ (stack initial).Contains p := fun h => scratchStack p ⟨toScratch, h⟩
    have prefix' : Within (initial.readReg64 .x0 + BitVec.ofNat 64 0) 24 p := by
      simpa only [BitVec.add_zero] using prefixBytes
    have off (offset len : Nat) (bound : offset + len ≤ 2^64) (low : 24 ≤ offset) :
        ¬ Within (initial.readReg64 .x0 + BitVec.ofNat 64 offset) len p :=
      span_separate _ _ 0 24 offset len (by decide) bound (.inl low) prefix'
    have result := memFrame p (fun h => offStack (anyInStack p h)) (by
      rw [written]
      exact fun h => off 11104 63 (by decide) (by decide)
        ((contains_iff_within _ (Crypto.HMACSHA256.regionSlice_valid _ _ _ scratchLoan.valid
          (by change 11104 + 63 ≤ 65536; decide)) _).mp h))
    rw [accessMemory] at result
    refine result.trans ((args.untouched p ?_).trans (headerPrepared_cells initial p ?_ ?_ ?_))
    · have h := off 11040 47 (by decide) (by decide)
      unfold maskInput
      rw [BitVec.add_assoc]
      exact h
    · exact fun h => offStack (frame_inside initial stackLoan p h)
    · exact off 11016 24 (by decide) (by decide)
    · have h := off 11096 24 (by decide) (by decide)
      unfold maskOutput maskInput
      rw [BitVec.add_assoc]
      exact h
  · intro p n starting
    apply ran.keeps_read
    rw [accessMemory]
    exact args.read p n starting
  · intro p n
    rw [ran.keeps_write, accessMemory]
    exact args.write p n
  · intro p inFrame
    have inParent := frame_inside _ stackLoan p inFrame
    have offScratch : ¬ (scratch initial).Contains p := fun h => scratchStack p ⟨h, inParent⟩
    have offStack : ¬ (wrapperStackRegion mask.cpu).Contains p := by
      rw [localStack]
      exact fun h => slice_offset initial p stackLoan h inFrame
    have a := memFrame p offStack (fun h => offScratch (anyInScratch p h))
    rw [accessMemory] at a
    refine a.trans ((args.untouched p (fun h => offScratch (in_header_copy _ scratchLoan p h))).trans ?_)
    rw [headerPrepared_memory]
    refine (listHeader_outside _ _ _ _ p ?_).trans (listHeader_outside _ _ _ _ p ?_)
    · intro h
      apply offScratch
      apply scratch_span initial scratchLoan (offset := 11096) (width := 24) (by decide) p
      unfold maskOutput maskInput at h
      rwa [BitVec.add_assoc] at h
    · exact fun h => offScratch (scratch_span initial scratchLoan (offset := 11016) (by decide) p h)

end Discv5.SendWhoareyou.ARM64
