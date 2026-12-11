import ImportedProofs.Discv5MessageDecrypt.ARM64.Platform
import ImportedProofs.Discv5MessageDecrypt.ARM64.Prelude
import ImportedProofs.Discv5MessageDecrypt.ARM64.SealedList

namespace Discv5.MessageDecrypt.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked Crypto.Reference
open Crypto.Baseline (Region CallAccess)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion_aligned regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (frameMem read64_eq_of_cells writeWords_canRead)
open Discv5.Copy.ARM64 (Within)
open Discv5.Bucket.ARM64 (read32_agrees)

open Crypto.AES128CTR.ARM64 (RegisterFrame platformReserved)

set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

theorem within_region {region : Region} (valid : region.Valid) (p : BitVec 64)
    (within : Within region.base region.bytes p) : region.Contains p := by
  obtain ⟨offset, fit, rfl⟩ := within
  exact caller_region_contains_offset _ valid _ fit

theorem staged_regs (s : State) :
    let ready := executeGuard (startGuard s)
    ready.readReg64 .x19 = s.readReg64 .x0 ∧ ready.readReg64 .x20 = s.readReg64 .x1 ∧
      ready.readReg64 .x21 = s.readReg64 .x2 ∧ ready.readReg64 .x22 = s.readReg64 .x3 ∧
      ready.readReg64 .x23 = (frameMem s 96#64).read64 (headerCountAddress s) := by
  have keep := guard_keeps_registers (startGuard s)
  exact ⟨(keep.regs 19#5 (by decide)).trans rfl, (keep.regs 20#5 (by decide)).trans rfl,
    (keep.regs 21#5 (by decide)).trans rfl, (keep.regs 22#5 (by decide)).trans rfl,
    (keep.regs 23#5 (by decide)).trans rfl⟩

def copySlice (s : State) (packet : ByteList) (header : Header) : Region :=
  regionSlice (packetBuffer s packet.size) (packet.offset + header.associated.size) (sealed packet.bytes header).size

def payloadSlice (s : State) (packet : ByteList) (header : Header) : Region :=
  regionSlice (sealedBuffer s) 24 (sealed packet.bytes header).size

structure PreparedCopy (base copy : BitVec 64) (s input : State) (packet : ByteList) (header : Header) : Prop where
  pc : input.pc = copy
  link : input.readReg64 .lr = base + 132#64
  stack : input.sp = privateStack s
  source : Discv5.Copy.ARM64.source input = (copySlice s packet header).base
  dest : Discv5.Copy.ARM64.destination input = (payloadSlice s packet header).base
  size : Discv5.Copy.ARM64.size input = (sealed packet.bytes header).size
  exactEntry : Discv5.Copy.ARM64.Entry input
  sourceByte : ∀ i : Fin (sealed packet.bytes header).size,
    input.mem.read8 (Discv5.Copy.ARM64.source input + BitVec.ofNat 64 i.val) =
      (sealed packet.bytes header)[i.val]!.toBitVec
  memories : input.mem = copyDescriptor (executeGuard (startGuard s))
  frame : ∀ p, ¬(wrapperStack s).Contains p → input.mem.cells p = s.mem.cells p
  saved : ∀ p, (saveBuffer s).Contains p → input.mem.cells p = (frameMem s 96#64).cells p
  key : input.readReg64 .x20 = s.readReg64 .x1
  nonceAAD : input.readReg64 .x19 = s.readReg64 .x0
  message : input.readReg64 .x22 = s.readReg64 .x3
  platform : RegisterFrame platformReserved s input

def throughCopyCallTrace (base copy : BitVec 64) (s : State) : List InstructionObservation :=
  preludeTrace s ++ (copyArgsTrace (base + 88#64) (privateStack s) (s.readReg64 .x2) ++
    [⟨base + 128#64, copy, privateStack s, privateStack s, []⟩])

theorem Entry.prepare_copy {base copy gcm calls s packet header key capacity}
    (entry : Entry base copy gcm calls s packet header key capacity)
    (enough : 17 ≤ (sealed packet.bytes header).size) :
    let input := called (readyCopy (executeGuard (startGuard s))) copy
    ∃ events, LinkedExecution (imageAt base copy gcm calls) s events input ∧
      events.length ≤ 33 ∧ PreparedCopy base copy s input packet header ∧
      events = throughCopyCallTrace base copy s := by
  let ready := executeGuard (startGuard s)
  let input := called (readyCopy ready) copy
  obtain ⟨beforeCopy, prefixRun, prefixSize, readyMem, readyStack, readyLive, readyCount, readyPC, exactPrelude⟩ := entry.prelude
  have atCopy : ready.pc = base + 88#64 := by
    rw [if_neg (Nat.not_lt_of_ge enough)] at readyPC
    exact readyPC
  obtain ⟨headerReg, keyReg, packetReg, outputReg, headerCount⟩ := staged_regs s
  obtain ⟨_, _, decoded⟩ := entry.matched
  have sealedFit : 24 + (sealed packet.bytes header).size ≤ (sealedBuffer s).bytes := by
    have := decoded.sealed_size.2
    change 24 + (sealed packet.bytes header).size ≤ 1304
    omega
  have packetFit : packet.offset + header.associated.size + (sealed packet.bytes header).size ≤
      (packetBuffer s packet.size).bytes := by
    obtain ⟨_, _, _, dataFit⟩ := entry.packetLayout
    have extent := decoded.sealed_size.1
    have headerFit := decoded.associated_bounds.2.2
    change _ ≤ packet.size
    omega
  have scratch := Writable.slice entry.stackAccess 1536 1304 (show 1536 + 1304 ≤ 2944 by decide)
  rw [← sealed_buffer_middle] at scratch
  have inScratch (p : BitVec 64) (h : (sealedBuffer s).Contains p) : (wrapperStack s).Contains p :=
    regionSlice_inside _ _ _ entry.stackAccess.valid (show 1536 + 1304 ≤ 2944 by decide) _ ((sealed_buffer_middle s) ▸ h)
  have save := Writable.slice entry.stackAccess 2848 96 (show 2848 + 96 ≤ 2944 by decide)
  rw [← save_buffer_last] at save
  have frame (p : BitVec 64) (away : ¬(wrapperStack s).Contains p) : input.mem.cells p = s.mem.cells p := by
    change (copyDescriptor ready).cells p = _
    rw [copy_descriptor_keeps, readyMem]
    · exact save_keeps_other_cells _ save.valid p (fun hit => away (entry.save_inside p hit))
    · intro hit
      apply away
      apply inScratch p
      change Within ready.sp 24 p at hit
      have within : Within (sealedBuffer s).base 24 p := by
        change Within (privateStack s) 24 p
        rwa [readyStack] at hit
      obtain ⟨offset, fit, rfl⟩ := within
      exact caller_region_contains_offset _ scratch.valid offset (by change offset < 1304; omega)
  have saved (p : BitVec 64) (inside : (saveBuffer s).Contains p) :
      input.mem.cells p = (frameMem s 96#64).cells p := by
    change (copyDescriptor ready).cells p = _
    rw [copy_descriptor_keeps, readyMem]
    intro hit
    change Within ready.sp 24 p at hit
    rw [readyStack] at hit
    have inSealed : (sealedBuffer s).Contains p := by
      obtain ⟨i, fit, rfl⟩ := hit
      exact caller_region_contains_offset _ scratch.valid i (by change i < 1304; omega)
    exact regionSlices_disjoint (wrapperStack s) 1536 1304 2848 96 entry.stackAccess.valid
      (by decide) (show 2848 + 96 ≤ 2944 by decide) p
      ⟨sealed_buffer_middle s ▸ inSealed, save_buffer_last s ▸ inside⟩
  have packetApart (p : BitVec 64) (hit : (packetBuffer s packet.size).Contains p) :
      ¬(wrapperStack s).Contains p :=
    fun written => (entry.exclusive p (.inl written)) (.inr (.inr (.inl hit)))
  have fixedPacket (p : BitVec 64) (hit : (packetBuffer s packet.size).Contains p) :
      input.mem.cells p = s.mem.cells p := frame p (packetApart p hit)
  have offsetGrant : (copyDescriptor ready).canRead (ready.readReg64 .x21 + 8#64) 8 = true := by
    rw [packetReg]
    have fit : 8 + 8 ≤ (packetBuffer s packet.size).bytes := by
      obtain ⟨minimum, _, offset, _⟩ := entry.packetLayout
      change _ ≤ packet.size
      omega
    have read := caller_region_read _ _ entry.packetAccess.valid entry.packetAccess.bytes 8 8 fit
    change s.mem.canRead (s.readReg64 .x2 + 8#64) 8 = true at read
    unfold copyDescriptor
    apply canRead_write64
    apply canRead_write64
    apply canRead_write64
    rw [readyMem]
    exact writeWords_canRead _ _ _ _ _ _ read
  have aligned : ready.spAligned = true := by
    apply beq_iff_eq.mpr
    change ready.sp &&& 15#64 = _
    rw [readyStack]
    exact stack_alignment (stackRegion_aligned s.sp 1408 entry.stackAligned (by decide)
      (by have := entry.stackAvailable; omega))
  have writes (off : Nat) (fit : off + 8 ≤ (sealedBuffer s).bytes) :
      ready.mem.canWrite (ready.sp + BitVec.ofNat 64 off) 8 = true := by
    rw [readyStack, readyMem]
    rw [frameMem, Crypto.HMACSHA256.ARM64.writeWords_canWrite]
    exact caller_region_write _ _ scratch.valid scratch.writes off 8 fit
  have loadedReady := prefixRun.keeps_code entry.wrapperImage
  obtain ⟨args, argsRun, argsSize, exactArgs⟩ := enter_copy entry.relocations atCopy loadedReady readyLive aligned
    (writes 16 (show 16 + 8 ≤ 1304 by decide))
    (by simpa using writes 0 (show 0 + 8 ≤ 1304 by decide))
    (writes 8 (show 8 + 8 ≤ 1304 by decide)) offsetGrant
  have path := prefixRun.append argsRun
  obtain ⟨initialAlign, frameAlign, frameWrite, _⟩ := entry.save_grants
  obtain ⟨readHeader, readPacket, _, _⟩ := entry.readCountFields
  have setupFrame := platform_setup s
  rw [setup_effect s initialAlign frameAlign frameWrite readHeader readPacket] at setupFrame
  have argumentFrame := platform_copy ready
  rw [copy_arguments_effect ready aligned (writes 16 (show 16 + 8 ≤ 1304 by decide))
    (by simpa using writes 0 (show 0 + 8 ≤ 1304 by decide))
    (writes 8 (show 8 + 8 ≤ 1304 by decide)) offsetGrant] at argumentFrame
  have platform := ((setupFrame.trans (platform_guard _)).trans argumentFrame).trans (platform_called _ copy)
  have returnPC : input.readReg64 .lr = base + 132#64 := by
    change ready.pc + 40#64 + 4#64 = _
    rw [atCopy]
    bv_omega
  have stack : input.sp = privateStack s := readyStack
  have headerWord : ready.readReg64 .x23 = BitVec.ofNat 64 header.associated.size := by
    have hBound := decoded.associated_bounds.2.1
    apply BitVec.eq_of_toNat_eq
    rw [headerCount, entry.readCountFields.2.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have bytesOffset : (copyDescriptor ready).read64 (ready.readReg64 .x21 + 8#64) =
      BitVec.ofNat 64 packet.offset := by
    rw [packetReg]
    apply Eq.trans _ entry.packetEncoding.offset
    apply read64_eq_of_cells
    intro j
    have bound : 8 + j.val < (packetBuffer s packet.size).bytes := by
      obtain ⟨minimum, _, offset, _⟩ := entry.packetLayout
      change _ < packet.size
      have := j.isLt
      omega
    have hit := caller_region_contains_offset (packetBuffer s packet.size) entry.packetAccess.valid
      (8 + j.val) bound
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at hit
    exact fixedPacket _ hit
  have source : Discv5.Copy.ARM64.source input = (copySlice s packet header).base := by
    change copySource ready = _
    rw [copySource, bytesOffset, packetReg, headerWord]
    unfold copySlice regionSlice packetBuffer
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  have dest : Discv5.Copy.ARM64.destination input = (payloadSlice s packet header).base := by
    change ready.sp + 24#64 = privateStack s + 24#64
    rw [readyStack]
  have size : Discv5.Copy.ARM64.size input = (sealed packet.bytes header).size := by
    have := decoded.sealed_size.2
    change (ready.readReg64 .x24).toNat = _
    rw [readyCount, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have sourceValid := regionSlice_valid _ _ _ entry.packetAccess.valid packetFit
  have outputValid := regionSlice_valid _ _ _ scratch.valid sealedFit
  have srcRegion : (⟨Discv5.Copy.ARM64.source input, Discv5.Copy.ARM64.size input⟩ : Region) =
      copySlice s packet header := by rw [source, size]; rfl
  have dstRegion : (⟨Discv5.Copy.ARM64.destination input, Discv5.Copy.ARM64.size input⟩ : Region) =
      payloadSlice s packet header := by rw [dest, size]; rfl
  have sourceInside (p : BitVec 64) (hit : (copySlice s packet header).Contains p) :
      (packetBuffer s packet.size).Contains p :=
    regionSlice_inside _ _ _ entry.packetAccess.valid packetFit _ hit
  have destInside (p : BitVec 64) (hit : (payloadSlice s packet header).Contains p) :
      (wrapperStack s).Contains p :=
    inScratch p (regionSlice_inside _ _ _ scratch.valid sealedFit _ hit)
  have noWriteCode (p : BitVec 64) (hit : (⟨copy,48⟩ : Region).Contains p) :
      ¬(wrapperStack s).Contains p := fun owned =>
    (entry.exclusive p (.inl owned)) (.inr (.inr (.inr (.inr (.inl hit)))))
  have image : Discv5.Copy.ARM64.ImageLoaded copy input.mem := by
    intro i
    obtain ⟨addressAligned, permitted, word⟩ := entry.copyImage i
    refine ⟨addressAligned, ?_, ?_⟩
    · apply (allPerm_true_iff _ (·.x) _ _).mpr
      intro j fit
      rw [path.keeps_permissions]
      exact (allPerm_true_iff _ (·.x) _ _).mp permitted j fit
    · refine (read32_agrees (before := s.mem) (after := input.mem) (fun j fit => ?_)).trans word
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact frame _ (noWriteCode _ (caller_region_contains_offset _ entry.copyValid _ (by change 4 * i.val + j < 48; have := i.isLt; omega)))
  have sourceReads : input.mem.canRead (Discv5.Copy.ARM64.source input) (Discv5.Copy.ARM64.size input) = true := by
    rw [source, size]
    simpa only [BitVec.add_zero] using caller_region_read input.mem (copySlice s packet header) sourceValid
      (fun p h => LinkedExecution.keeps_read path p 1 (entry.packetAccess.bytes p (sourceInside p h))) 0 _ (by simp [copySlice, regionSlice])
  have destWrites : input.mem.canWrite (Discv5.Copy.ARM64.destination input) (Discv5.Copy.ARM64.size input) = true := by
    rw [dest, size]
    simpa only [BitVec.add_zero] using caller_region_write input.mem (payloadSlice s packet header) outputValid
      (fun p h => LinkedExecution.keeps_write path p (entry.stackAccess.writes p (destInside p h))) 0 _ (by simp [payloadSlice, regionSlice])
  have wrapperAligned : base.toNat % 4 = 0 := (codeLoaded_iff.mp entry.wrapperImage).1
  have linkAligned : (input.readReg64 .lr).toNat % 4 = 0 := by
    rw [returnPC, BitVec.toNat_add]
    change ((base.toNat + 132) % 2^64) % 4 = 0
    omega
  have linkExec : input.mem.canExec (input.readReg64 .lr) 4 = true := by
    let linkState := input.setPC (input.readReg64 .lr)
    have site : (program base calls).fetch linkState.pc = some gcmArguments[0]! :=
      wrapper_fetch (s := linkState) (off := 132) returnPC (by decide) rfl
    exact fetchMem_some_canExec _ _ _ _ (loaded_fetch_of_fetch (path.keeps_code entry.wrapperImage) site)
  have linkOutside : ¬Within copy 48 (Discv5.Copy.ARM64.continuation input) := by
    intro hit
    have valid : (⟨base, 200⟩ : Region).Valid := (codeLoaded_iff.mp entry.wrapperImage).2.1
    have link := caller_region_contains_offset ⟨base, 200⟩ valid 132 (show 132 < 200 by decide)
    apply entry.copyWrapper _ ⟨within_region entry.copyValid _ hit, ?_⟩
    change (⟨base, 200⟩ : Region).Contains (input.readReg64 .lr)
    rwa [returnPC]
  have checkSrc : (⟨Discv5.Copy.ARM64.source input, Discv5.Copy.ARM64.size input⟩ : Region).Valid := by
    rwa [srcRegion]
  have checkDst : (⟨Discv5.Copy.ARM64.destination input, Discv5.Copy.ARM64.size input⟩ : Region).Valid := by
    rwa [dstRegion]
  have copyEntry : Discv5.Copy.ARM64.Entry input := by
    refine ⟨⟨⟨image, readyLive, linkOutside⟩, rfl, destWrites, sourceReads, ?_, ?_⟩,
      entry.copyValid, checkSrc, checkDst, ?_, linkAligned, linkExec⟩
    · intro p code output
      exact noWriteCode p (within_region entry.copyValid p code)
        (destInside p (dstRegion ▸ within_region checkDst p output))
    · intro p src output
      exact packetApart p (sourceInside p (srcRegion ▸ within_region checkSrc p src))
        (destInside p (dstRegion ▸ within_region checkDst p output))
    · rw [stack]
      exact stackRegion_aligned s.sp 1408 entry.stackAligned (by decide) (by have := entry.stackAvailable; omega)
  refine ⟨beforeCopy ++ args, path, ?_, ⟨rfl, returnPC, stack, source, dest, size, copyEntry, ?_, rfl,
    frame, saved, keyReg, headerReg, outputReg, platform⟩, ?_⟩
  · rw [List.length_append, argsSize]
    omega
  · intro i
    have index : header.associated.size + i.val < packet.bytes.size := by
      have fit := ByteArray.getElem_extract_aux (show i.val < (sealed packet.bytes header).size from i.isLt)
      exact fit
    have before := entry.packetEncoding.bytes ⟨header.associated.size + i.val, index⟩
    have inPacket := caller_region_contains_offset (packetBuffer s packet.size) entry.packetAccess.valid
      (packet.offset + (header.associated.size + i.val)) (by obtain ⟨_, _, _, fit⟩ := entry.packetLayout; change _ < packet.size; omega)
    have location : Discv5.Copy.ARM64.source input + BitVec.ofNat 64 i.val =
        (packetBuffer s packet.size).base + BitVec.ofNat 64 (packet.offset + (header.associated.size + i.val)) := by
      rw [source]
      unfold copySlice regionSlice
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
    rw [location]
    have extracted : packet.bytes[header.associated.size + i.val]! = (sealed packet.bytes header)[i.val]! := by
      calc
        _ = packet.bytes[header.associated.size + i.val] := getElem!_pos packet.bytes (header.associated.size + i.val) index
        _ = (sealed packet.bytes header)[i.val] := (ByteArray.getElem_extract i.isLt).symm
        _ = _ := (getElem!_pos (sealed packet.bytes header) i.val i.isLt).symm
    exact (read8_of_cell _ (fixedPacket _ inPacket)).trans (before.trans (congrArg UInt8.toBitVec extracted))

  · rw [exactPrelude, exactArgs, atCopy, readyStack, packetReg, throughCopyCallTrace]

end Discv5.MessageDecrypt.ARM64
