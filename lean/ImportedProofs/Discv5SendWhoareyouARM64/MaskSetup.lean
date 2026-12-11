import ImportedProofs.Discv5SendWhoareyouARM64.HeaderCopy

namespace Discv5.SendWhoareyou.ARM64

open Arm64
open Crypto.Baseline (Region)
open Crypto.AES128CTR.ARM64
open Crypto.ARM64.Imported (caller_region_contains_offset canRead_write64)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_canWrite)
open Discv5.Copy.ARM64 (Within readBytes destination source size continuation)

set_option maxRecDepth 8192

private theorem listHeader_readable (before : Memory) (ptr extent count p : Address) (n : Nat)
    (readable : before.canRead p n = true) : (listHeader before ptr extent count).canRead p n = true := by
  unfold listHeader
  exact canRead_write64 _ _ _ _ _ (canRead_write64 _ _ _ _ _ (canRead_write64 _ _ _ _ _ readable))

private theorem header_readable (s : State) (p : Address) (n : Nat) (read : s.mem.canRead p n = true) :
    (headerPrepared s).mem.canRead p n = true := by
  rw [headerPrepared_memory]
  exact listHeader_readable _ _ _ _ _ _ (listHeader_readable _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ read))

private theorem header_writable (s : State) (p : Address) (n : Nat) :
    (headerPrepared s).mem.canWrite p n = s.mem.canWrite p n := by
  rw [headerPrepared_memory, listHeader_canWrite, listHeader_canWrite]
  exact writeWords_canWrite _ _ _ _ _ _

structure HeaderArguments (initial after : State) : Prop where
  pc : after.pc = initial.pc + 108#64
  sp : after.sp = initial.sp - 96#64
  slotPtr : after.readReg64 .x19 = initial.readReg64 .x1
  inputPtr : after.readReg64 .x20 = maskInput (initial.readReg64 .x0)
  outputPtr : after.readReg64 .x21 = maskOutput (initial.readReg64 .x0)
  scratchPtr : after.readReg64 .x28 = initial.readReg64 .x0
  running : after.status = .Running
  payload : readBytes after.mem (after.readReg64 .x20 + 24#64) 47 =
    readBytes initial.mem (initial.readReg64 .x1 + 88#64) 47
  read : ∀ p n, initial.mem.canRead p n = true → after.mem.canRead p n = true
  write : ∀ p n, after.mem.canWrite p n = initial.mem.canWrite p n
  untouched : ∀ p, ¬ Within (maskInput (initial.readReg64 .x0) + 24#64) 47 p →
    after.mem.cells p = (headerPrepared initial).mem.cells p

/-- Ordinary-memory grants survive the wrapper header stores and the actual Copy. -/
theorem header_arguments {initial : State} {target : Address} {challenge : Challenge}
    (entry : Discv5.Copy.ARM64.Entry (called (headerPrepared initial) target))
    (loan : ChallengeLoan initial challenge)
    (stable : ∀ p, (slot initial).Contains p → (headerPrepared initial).mem.cells p = initial.mem.cells p) :
    ∃ after events, Discv5.Copy.ARM64.Completed (called (headerPrepared initial) target) after events ∧
      HeaderArguments initial after := by
  have bytes := preparedHeader_bytes loan stable
  obtain ⟨after, events, ran, pc, sp, slotPtr, inputPtr, outputPtr, scratchPtr, copied, untouched, _⟩ :=
    copied_header target challenge entry bytes
  have memory := copy_memory entry ran
  change after.mem = (headerPrepared initial).mem.writeBytes _ _ at memory
  refine ⟨after, events, ran, ⟨pc, sp, slotPtr, inputPtr, outputPtr, scratchPtr, ran.2.2, ?_, ?_, ?_, untouched⟩⟩
  · rw [inputPtr, copied, loan.header]
  · intro p n readable
    rw [memory]
    exact Discv5.Bucket.ARM64.write_bytes_preserves_read _ _ _ _ _ (header_readable _ _ _ readable)
  · intro p n
    rw [memory]
    change ((headerPrepared initial).mem.writeBytes _ _).allPerm _ p n = _
    rw [Discv5.Copy.ARM64.writeBytes_allPerm]
    exact header_writable _ _ _

private theorem offset_same (ptr : Address) (x y : Nat) (hx : x < 2^64) (hy : y < 2^64)
    (h : ptr + BitVec.ofNat 64 x = ptr + BitVec.ofNat 64 y) : x = y := by
  rw [BitVec.add_right_inj] at h
  have nat := congrArg BitVec.toNat h
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using nat

theorem span_separate (ptr p : Address) (left l right r : Nat)
    (lBound : left + l ≤ 2^64) (rBound : right + r ≤ 2^64) (g : left + l ≤ right ∨ right + r ≤ left)
    (here : Within (ptr + BitVec.ofNat 64 left) l p) : ¬ Within (ptr + BitVec.ofNat 64 right) r p := by
  obtain ⟨i, hi, one⟩ := here
  rintro ⟨j, hj, two⟩
  have eq := one.symm.trans two
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at eq
  have := offset_same ptr _ _ (by omega) (by omega) eq
  omega

private theorem read64_stable {before after : Memory} (ptr : Address)
    (stable : ∀ p, Within ptr 8 p → after.cells p = before.cells p) : after.read64 ptr = before.read64 ptr := by
  apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
  intro i
  exact stable _ ⟨i.val, i.isLt, rfl⟩

theorem mask_input_encoding {s after : State} {challenge : Challenge}
    (args : HeaderArguments s after) (loan : ChallengeLoan s challenge) :
    Crypto.HMACSHA256.EncodedByteList after.mem (after.readReg64 .x20) (Challenge.inputList challenge) := by
  let addr := maskInput (s.readReg64 .x0)
  let header := listHeader (Crypto.HMACSHA256.ARM64.frameMem s 96#64) addr 72#64 47#64
  have stored := listHeader_words (Crypto.HMACSHA256.ARM64.frameMem s 96#64) addr 72#64 47#64
  have held (off : Nat) (fit : off + 8 ≤ 24) : after.mem.read64 (addr + BitVec.ofNat 64 off) =
      header.read64 (addr + BitVec.ofNat 64 off) := by
    apply read64_stable
    intro p inside
    have unmodified : ¬ Within (addr + 24#64) 47 p :=
      span_separate addr p off 8 24 47 (by omega) (by decide) (.inl fit) inside
    have other : ¬ Within (addr + 80#64) 24 p :=
      span_separate addr p off 8 80 24 (by omega) (by decide) (.inl (by omega)) inside
    refine (args.untouched p unmodified).trans ?_
    have eq := congrArg (fun m : Memory => m.cells p) (headerPrepared_memory s)
    have fixed := listHeader_outside
      (listHeader (Crypto.HMACSHA256.ARM64.frameMem s 96#64) (maskInput (s.readReg64 .x0)) 72#64 47#64)
      (maskOutput (s.readReg64 .x0)) 72#64 0#64 p other
    change (headerPrepared s).mem.cells p =
      (listHeader (listHeader (Crypto.HMACSHA256.ARM64.frameMem s 96#64) (maskInput (s.readReg64 .x0))
        72#64 47#64) (maskOutput (s.readReg64 .x0)) 72#64 0#64).cells p at eq
    dsimp only [header, addr]
    exact eq.trans fixed
  apply encoded_maskInput
  · rw [args.inputPtr]
    have h := held 0 (by decide)
    simp only [BitVec.add_zero] at h
    exact h.trans stored.1
  · rw [args.inputPtr]
    exact (held 8 (by decide)).trans stored.2.1
  · rw [args.inputPtr]
    exact (held 16 (by decide)).trans stored.2.2
  · rw [args.payload, loan.header]

theorem mask_output_capacity {s after : State} (args : HeaderArguments s after) :
    after.mem.read64 (after.readReg64 .x21) = 72#64 := by
  rw [args.outputPtr]
  have stored := listHeader_words
    (listHeader (Crypto.HMACSHA256.ARM64.frameMem s 96#64) (maskInput (s.readReg64 .x0)) 72#64 47#64)
    (maskOutput (s.readReg64 .x0)) 72#64 0#64
  have read : after.mem.read64 (maskOutput (s.readReg64 .x0)) =
      (headerPrepared s).mem.read64 (maskOutput (s.readReg64 .x0)) := by
    apply read64_stable
    intro p inside
    apply args.untouched
    exact span_separate (maskInput (s.readReg64 .x0)) p 80 8 24 47 (by decide) (by decide)
      (.inr (by decide)) inside
  rw [read, headerPrepared_memory]
  exact stored.1

theorem mask_entry {s after : State} {base : Address} {challenge : Challenge}
    (args : HeaderArguments s after) (stackLoan : StackLoan s) (scratchLoan : ScratchLoan s)
    (challengeLoan : ChallengeLoan s challenge)
    (scratchStack : (scratch s).Disjoint (stack s)) (slotStack : (slot s).Disjoint (stack s))
    (slotScratch : (slot s).Disjoint (scratch s))
    (stableSlot : ∀ p, (slot s).Contains p → (headerPrepared s).mem.cells p = s.mem.cells p)
    (code : CtrCodeLoaded base after.mem) (literals : CtrLiteralsLoaded base after.mem)
    (returnOutside : ∀ routine : CtrRoutine, (routine.program base).fetch (s.pc + 128#64) = none) :
    ∃ entry : MaskEntry base, entry.cpu = called (maskPrepared after) (CtrRoutine.wrapper.address base) ∧
      MaskPrepared entry challenge := by
  let child := called (maskPrepared after) (CtrRoutine.wrapper.address base)
  obtain ⟨pc, status, sp, mem, exit, keyPtr, counterPtr, inputPtr, outputPtr⟩ :=
    mask_args after (CtrRoutine.wrapper.address base)
  have spStart : child.sp = s.sp - 96#64 := sp.trans args.sp
  have spValue : child.sp.toNat = s.sp.toNat - 96 := by
    rw [spStart, BitVec.toNat_sub]
    change (2^64 - 96 + s.sp.toNat) % 2^64 = s.sp.toNat - 96
    have small := s.sp.isLt
    have enough := stackLoan.available
    have expanded : 2^64 - 96 + s.sp.toNat = (s.sp.toNat - 96) + 2^64 := by omega
    rw [expanded, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have stackChild : wrapperStackRegion child = regionSlice (stack s) 0 1424 := by
    unfold wrapperStackRegion
    change (⟨child.sp - 1424#64, 1424⟩ : Region) = _
    unfold stack
    rw [spStart, BitVec.sub_sub, stackRegion_slice s.sp 1520 0 1424 (by decide)]
    rfl
  let input := regionSlice (scratch s) 11016 72
  let output := regionSlice (scratch s) 11096 72
  let key := regionSlice (slot s) 0 16
  let counter := regionSlice (slot s) 72 16
  have inputRegion : wrapperInputRegion child 72 = input := by
    change (⟨child.readReg64 .x2, 72⟩ : Region) = input
    rw [inputPtr, args.inputPtr]
    rfl
  have outputRegion : wrapperOutputRegion child 72 = output := by
    change (⟨child.readReg64 .x3, 72⟩ : Region) = output
    rw [outputPtr, args.outputPtr]
    simp only [maskOutput, maskInput, BitVec.add_assoc]
    rfl
  have keyRegion : wrapperKeyRegion child = key := by
    change (⟨child.readReg64 .x0, 16⟩ : Region) = key
    rw [keyPtr, args.slotPtr]
    simp only [key, regionSlice, BitVec.add_zero]
    rfl
  have counterRegion : wrapperCounterRegion child = counter := by
    change (⟨child.readReg64 .x1, 16⟩ : Region) = counter
    rw [counterPtr, args.slotPtr]
    rfl
  have iv : counter.Valid := regionSlice_valid _ _ _ challengeLoan.valid (by change 72 + 16 ≤ 136; decide)
  have kv : key.Valid := regionSlice_valid _ _ _ challengeLoan.valid (by change 0 + 16 ≤ 136; decide)
  have inv : input.Valid := regionSlice_valid _ _ _ scratchLoan.valid (by change 11016 + 72 ≤ 65536; decide)
  have ov : output.Valid := regionSlice_valid _ _ _ scratchLoan.valid (by change 11096 + 72 ≤ 65536; decide)
  have insideStack (p) : (wrapperStackRegion child).Contains p → (stack s).Contains p := by
    rw [stackChild]
    exact regionSlice_inside _ _ _ (stackRegion_valid _ _ stackLoan.available) (by change 0 + 1424 ≤ 1520; decide) p
  have insideInput (p) : (wrapperInputRegion child 72).Contains p → (scratch s).Contains p := by
    rw [inputRegion]
    exact regionSlice_inside _ _ _ scratchLoan.valid (by change 11016 + 72 ≤ 65536; decide) p
  have insideOutput (p) : (wrapperOutputRegion child 72).Contains p → (scratch s).Contains p := by
    rw [outputRegion]
    exact regionSlice_inside _ _ _ scratchLoan.valid (by change 11096 + 72 ≤ 65536; decide) p
  have insideKey (p) : (wrapperKeyRegion child).Contains p → (slot s).Contains p := by
    rw [keyRegion]
    exact regionSlice_inside _ _ _ challengeLoan.valid (by change 0 + 16 ≤ 136; decide) p
  have insideCounter (p) : (wrapperCounterRegion child).Contains p → (slot s).Contains p := by
    rw [counterRegion]
    exact regionSlice_inside _ _ _ challengeLoan.valid (by change 72 + 16 ≤ 136; decide) p
  have encoded : Crypto.HMACSHA256.EncodedByteList child.mem (child.readReg64 .x2) (Challenge.inputList challenge) := by
    rw [mem, inputPtr]
    exact mask_input_encoding args challengeLoan
  have encodedExtent : outputCapacity child = 72#64 := by
    unfold outputCapacity
    rw [mem, outputPtr, mask_output_capacity args]
  have encodedOffset : wrapperPayloadOffset child = 24#64 := encoded.offset
  have encodedCount : inputCount child = 47#64 := by
    rw [inputCount, encoded.count]
    change BitVec.ofNat 64 challenge.headerBytes.toArray.size = _
    rw [List.size_toArray, header_size]
  have regions : WrapperSuccessRegions child 72 72 := by
    refine ⟨?_, ?_, inputRegion.symm ▸ inv, outputRegion.symm ▸ ov, keyRegion.symm ▸ kv, counterRegion.symm ▸ iv,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [spValue]; have := stackLoan.available; omega
    · rw [spValue]; have := stackLoan.available; have := stackLoan.aligned; omega
    · rw [encodedOffset]; decide
    · rw [encodedOffset, encodedCount]; decide
    · rw [encodedExtent]; decide
    · rintro p ⟨a, b⟩; exact scratchStack p ⟨insideInput p b, insideStack p a⟩
    · rintro p ⟨a, b⟩; exact scratchStack p ⟨insideOutput p b, insideStack p a⟩
    · rintro p ⟨a, b⟩; exact slotStack p ⟨insideKey p b, insideStack p a⟩
    · rintro p ⟨a, b⟩; exact slotStack p ⟨insideCounter p b, insideStack p a⟩
    · rw [outputRegion, inputRegion]
      rintro p ⟨a, b⟩
      exact span_separate (s.readReg64 .x0) p 11096 72 11016 72 (by decide) (by decide) (.inr (by decide))
        ((contains_iff_within output ov p).mp a) ((contains_iff_within input inv p).mp b)
    · rintro p ⟨a, b⟩; exact slotScratch p ⟨insideCounter p b, insideOutput p a⟩
    · rintro p ⟨a, b⟩; exact slotScratch p ⟨insideKey p b, insideOutput p a⟩
    · intro p h; rw [mem]; exact args.read _ _ (stackLoan.read p (insideStack p h))
    · intro p h; rw [mem, args.write]; exact stackLoan.write p (insideStack p h)
    · intro p h; rw [mem]; exact args.read _ _ (challengeLoan.read p (insideKey p h))
    · intro p h; rw [mem]; exact args.read _ _ (challengeLoan.read p (insideCounter p h))
    · intro p h; rw [mem]; exact args.read _ _ (scratchLoan.read p (insideInput p h))
    · intro p h; rw [mem]; exact args.read _ _ (scratchLoan.read p (insideOutput p h))
    · intro p h; rw [mem, args.write]; exact scratchLoan.write p (insideOutput p h)
  have stable (p : Address) (h : (slot s).Contains p) : child.mem.cells p = s.mem.cells p := by
    rw [mem]
    refine (args.untouched p ?_).trans (stableSlot p h)
    intro modified
    apply slotScratch p
    refine ⟨h, scratch_span s scratchLoan (offset := 11040) (width := 47) (by decide) p ?_⟩
    unfold maskInput at modified
    rwa [BitVec.add_assoc] at modified
  have keyEncoding (i : Fin 16) :
      child.mem.read8 (child.readReg64 .x0 + BitVec.ofNat 64 i.val) =
        (EthLibPacket.Networking.Discv5.maskingKey challenge.peer)[i].toBitVec := by
    rw [keyPtr, args.slotPtr]
    refine Eq.trans ?_ (challengeLoan.key i)
    unfold Memory.read8
    rw [stable (s.readReg64 .x1 + BitVec.ofNat 64 i.val) (caller_region_contains_offset (slot s) challengeLoan.valid i.val (by
      have := i.isLt; change i.val < 136; omega))]
  have counterEncoding (i : Fin 16) :
      child.mem.read8 (child.readReg64 .x1 + BitVec.ofNat 64 i.val) = challenge.iv[i].toBitVec := by
    rw [counterPtr, args.slotPtr]
    refine Eq.trans ?_ (challengeLoan.iv i)
    unfold Memory.read8
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [stable (s.readReg64 .x1 + BitVec.ofNat 64 (72 + i.val)) (caller_region_contains_offset (slot s) challengeLoan.valid (72 + i.val) (by
      have := i.isLt; change 72 + i.val < 136; omega))]
  let entry : MaskEntry base := ⟨child, EthLibPacket.Networking.Discv5.maskingKey challenge.peer,
    challenge.iv, Challenge.inputList challenge, regions, input_layout challenge, Nat.le_refl _,
    encoded, keyEncoding, counterEncoding, pc, status.trans args.running, mem ▸ code, mem ▸ literals, by
      intro routine
      change (routine.program base).fetch (continuation child) = none
      rw [exit, args.pc, BitVec.add_assoc]
      exact returnOutside routine⟩
  refine ⟨entry, rfl, ⟨rfl, rfl, rfl, ?_⟩⟩
  change (outputCapacity child).toNat = 72
  rw [encodedExtent]
  rfl

end Discv5.SendWhoareyou.ARM64
