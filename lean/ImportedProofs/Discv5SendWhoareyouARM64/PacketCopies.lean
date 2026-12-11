import ImportedProofs.Discv5SendWhoareyouARM64.PacketMemory

namespace Discv5.SendWhoareyou.ARM64

open Arm64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (InstructionObservation caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.AES128CTR.ARM64 (CtrRoutine)
open Discv5.Copy.ARM64 (Within readBytes destination source size continuation kept)

set_option maxRecDepth 8192

private theorem packet_copy_entry {s child : State} {copy ret : Address} {offset len : Nat}
    {sourceRegion : Region} (memory : PacketMemory s child) (stackLoan : StackLoan s)
    (scratchLoan : ScratchLoan s) (code : CopyImageLoan copy s)
    (atCopy : child.pc = copy) (running : child.status = .Running) (sp : child.sp = s.sp - 96#64)
    (returnAddress : continuation child = ret)
    (returnAligned : ret.toNat % 4 = 0) (returnExecutable : child.mem.canExec ret 4 = true)
    (returnOutside : ¬ Within copy 48 ret)
    (length : size child = len) (atDst : destination child = s.readReg64 .x0 + BitVec.ofNat 64 offset)
    (atSrc : source child = sourceRegion.base) (srcLength : len = sourceRegion.bytes)
    (fit : offset + len ≤ 65536) (srcValid : sourceRegion.Valid)
    (srcRead : ∀ p, sourceRegion.Contains p → s.mem.canRead p 1 = true)
    (apart : sourceRegion.Disjoint (regionSlice (scratch s) offset len)) : Discv5.Copy.ARM64.Entry child := by
  have image := memory.copy_code code
  let dst := regionSlice (scratch s) offset len
  have valid : dst.Valid := regionSlice_valid _ _ _ scratchLoan.valid fit
  apply copy_entry
  · rwa [atCopy]
  · exact running
  · rw [sp, BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64)]
    change (2^64 - 96 + s.sp.toNat) % 16 = 0
    rw [Nat.add_mod, stackLoan.aligned]
  · change (continuation child).toNat % 4 = 0
    rwa [returnAddress]
  · change child.mem.canExec (continuation child) 4 = true
    rwa [returnAddress]
  · change ¬ Within child.pc 48 (continuation child)
    rwa [atCopy, returnAddress]
  · change child.pc.toNat + 48 ≤ 2^64
    rw [atCopy]
    exact code.valid
  · change (destination child).toNat + size child ≤ 2^64
    rw [atDst, length]
    exact valid
  · change (source child).toNat + size child ≤ 2^64
    rw [atSrc, length, srcLength]
    exact srcValid
  · change child.mem.canWrite (destination child) (size child) = true
    rw [atDst, length, memory.writes]
    exact scratch_writes s scratchLoan offset len fit
  · change child.mem.canRead (source child) (size child) = true
    rw [atSrc, length, srcLength]
    apply memory.reads
    have read := Crypto.ARM64.Imported.caller_region_read _ _ srcValid srcRead 0 sourceRegion.bytes (Nat.zero_add _).le
    simpa only [BitVec.add_zero] using read
  · intro p inImage inDest
    change Within child.pc 48 p at inImage
    change Within (destination child) (size child) p at inDest
    rw [atCopy] at inImage
    rw [atDst, length] at inDest
    exact code.scratchApart p ⟨(contains_iff_within _ code.valid p).mpr inImage,
      scratch_span s scratchLoan fit p inDest⟩
  · intro p inSrc inDest
    change Within (source child) (size child) p at inSrc
    change Within (destination child) (size child) p at inDest
    rw [atSrc, length, srcLength] at inSrc
    rw [atDst, length] at inDest
    exact apart p ⟨(contains_iff_within _ srcValid p).mpr inSrc,
      (contains_iff_within dst valid p).mpr inDest⟩

structure PacketCopiesExit (s out : State) (challenge : Challenge) : Prop where
  pc : out.pc = s.pc + 188#64
  sp : out.sp = s.sp - 96#64
  live : out.status = .Running
  scratchReg : out.readReg64 .x28 = s.readReg64 .x0
  slotReg : out.readReg64 .x19 = s.readReg64 .x1
  memory : PacketMemory s out
  packet : readBytes out.mem (packetList (s.readReg64 .x0) + 24#64) 63 =
    challenge.wireBytes.data.toList.map UInt8.toBitVec
  count : out.mem.read64 (packetList (s.readReg64 .x0) + 16#64) = 63#64

theorem packet_copies {s maskOut : State} {copy ctr send : Address} {calls : CallWords} {challenge : Challenge}
    (entry : PrefixEntry s copy ctr send calls challenge) (masked : MaskExit s maskOut challenge)
    (afterIVOutside : ¬ Within copy 48 (s.pc + 176#64))
    (afterMaskedOutside : ¬ Within copy 48 (s.pc + 188#64)) :
    ∃ ivOut out ivSetup ivBL ivTrace maskedSetup maskedBL maskedTrace,
      Replay (program calls s.pc) maskOut Fragment.prepareIV.operations ivSetup (ivPrepared maskOut) ∧
      Replay (program calls s.pc) (ivPrepared maskOut) [.bl (Callee.copyIV.displacement s.pc copy
        (CtrRoutine.wrapper.address ctr) send)] ivBL (called (ivPrepared maskOut) copy) ∧
      Discv5.Copy.ARM64.Completed (called (ivPrepared maskOut) copy) ivOut ivTrace ∧
      Replay (program calls s.pc) ivOut Fragment.prepareMasked.operations maskedSetup (maskedPrepared ivOut) ∧
      Replay (program calls s.pc) (maskedPrepared ivOut) [.bl (Callee.copyMasked.displacement s.pc copy
        (CtrRoutine.wrapper.address ctr) send)] maskedBL (called (maskedPrepared ivOut) copy) ∧
      Discv5.Copy.ARM64.Completed (called (maskedPrepared ivOut) copy) out maskedTrace ∧
      PacketCopiesExit s out challenge ∧ Discv5.Copy.ARM64.Entry (called (ivPrepared maskOut) copy) ∧
      Discv5.Copy.ARM64.Entry (called (maskedPrepared ivOut) copy) := by
  let packet := packetList (s.readReg64 .x0)
  let outmask := maskOutput (s.readReg64 .x0)
  let first := called (ivPrepared maskOut) copy
  have ivPrep := prepare_iv_of_loan maskOut (masked.scratchPtr ▸ entry.scratchLoan.valid) (by
    intro p held
    rw [masked.writable]
    rw [masked.scratchPtr] at held
    exact entry.scratchLoan.write p held)
  have args := iv_args maskOut copy
  change first.pc = _ ∧ first.status = _ ∧ first.sp = _ ∧ continuation first = _ ∧
    destination first = _ ∧ source first = _ ∧ size first = _ ∧ first.mem = _ ∧ _ at args
  obtain ⟨ipc, iStatus, isp, iRet, idst, isrc, ilen, iMemory, iSlot, _, iMask, _, iScratch⟩ := args
  have preparedMemory : PacketMemory s (ivPrepared maskOut) := PacketMemory.iv_setup masked
    entry.stackLoan entry.scratchLoan entry.scratchStack
  have firstMemory : PacketMemory s first := by
    exact ⟨preparedMemory.stable, preparedMemory.scratchPrefix, preparedMemory.reads, preparedMemory.writes, preparedMemory.frame⟩
  have ivLive : (ivPrepared maskOut).status = .Running := iStatus.trans masked.running
  obtain ⟨ivSetup, prepRan, prepPC⟩ := fragment_execution (calls := calls) Fragment.prepareIV masked.pc
    (masked.packet_memory.code entry.own) (ivPrep.symm ▸ ivLive)
  rw [ivPrep] at prepRan prepPC
  have ivBL := call_execution Callee.copyIV entry.relocated prepPC (preparedMemory.code entry.own) ivLive
  have returnIV : continuation first = s.pc + 176#64 := by rw [iRet, masked.pc, BitVec.add_assoc]; rfl
  have nextWord : decode ((words calls)[44]!) = some (.addSubImm .W64 .ADD .x1 .x21 24 false) := by
    change decode 0x910062a1#32 = _
    decide +kernel
  have ⟨ivAlign, ivExec⟩ := CodeLoan.resume firstMemory entry.own ⟨44, by decide⟩ _ nextWord
  let ivSource := regionSlice (slot s) 72 16
  have ivFit : ivSource.Valid := regionSlice_valid _ _ _ entry.challengeLoan.valid (by change 72 + 16 ≤ 136; decide)
  have ivPtr : source first = ivSource.base := by rw [isrc, masked.slotPtr]; rfl
  have ivDst : destination first = s.readReg64 .x0 + BitVec.ofNat 64 6800 := by
    rw [idst, masked.scratchPtr, packetList, BitVec.add_assoc]
    rfl
  have ivEntry : Discv5.Copy.ARM64.Entry first := packet_copy_entry firstMemory entry.stackLoan entry.scratchLoan
    entry.copyLoan ipc (iStatus.trans masked.running) (isp.trans masked.sp) returnIV ivAlign ivExec afterIVOutside
    ilen ivDst ivPtr rfl (by decide) ivFit
    (fun p h => entry.challengeLoan.read p (regionSlice_inside _ _ _ entry.challengeLoan.valid
      (by change 72 + 16 ≤ 136; decide) p h))
    (fun p h => entry.slotScratch p ⟨regionSlice_inside _ _ _ entry.challengeLoan.valid
      (by change 72 + 16 ≤ 136; decide) p h.1, regionSlice_inside _ _ _ entry.scratchLoan.valid
      (by change 6800 + 16 ≤ 65536; decide) p h.2⟩)
  obtain ⟨ivOut, ivTrace, ivRan, _, afterIV, ivABI, nextDst, ivBytes, _, ivFrame, _⟩ := linked_copy ivEntry
  have ivOutMemory := firstMemory.copy entry.stackLoan entry.scratchStack ivEntry ivRan (fun p h => by
    rw [ivDst, ilen] at h
    exact scratch_span s entry.scratchLoan (offset := 6800) (by decide) p h) (fun p h => by
    rw [ivDst, ilen]
    apply pointer_separate _ p 0 24 6800 16 (by decide) (by decide) (.inl (by decide))
    simpa only [BitVec.add_zero] using h)
  have ivOutPC : ivOut.pc = s.pc + 176#64 := afterIV.trans returnIV
  have ivOutSP : ivOut.sp = s.sp - 96#64 := (congrArg State.sp ivABI).trans (isp.trans masked.sp)
  have ivOutSlot : ivOut.readReg64 .x19 = s.readReg64 .x1 := (copy_kept _ _ ivABI (r := 19#5) (by decide)).trans
    (iSlot.trans masked.slotPtr)
  have ivOutScratch : ivOut.readReg64 .x28 = s.readReg64 .x0 := (copy_kept _ _ ivABI (r := 28#5) (by decide)).trans
    (iScratch.trans masked.scratchPtr)
  have ivOutMask : ivOut.readReg64 .x21 = outmask := (copy_kept _ _ ivABI (r := 21#5) (by decide)).trans
    (iMask.trans masked.maskPtr)
  have ivOutDst : destination ivOut = packet + 40#64 := by
    rw [nextDst, idst, masked.scratchPtr, ilen, BitVec.add_assoc]
    rfl
  have ivOutBytes : readBytes ivOut.mem (packet + 24#64) 16 = challenge.iv.toList.map UInt8.toBitVec := by
    rw [idst, masked.scratchPtr, ilen, isrc, masked.slotPtr] at ivBytes
    exact ivBytes.trans (firstMemory.iv_encoded entry.challengeLoan entry.slotStack entry.slotScratch)
  have stillMasked : readBytes ivOut.mem (outmask + 24#64) 47 = challenge.maskedHeader.data.toList.map UInt8.toBitVec := by
    have unchanged : readBytes ivOut.mem (outmask + 24#64) 47 = readBytes maskOut.mem (outmask + 24#64) 47 := by
      apply readBytes_preserved
      intro p hit
      have known : Within (s.readReg64 .x0 + BitVec.ofNat 64 11120) 47 p := by
        change Within (((s.readReg64 .x0 + 11016#64) + 80#64) + 24#64) 47 p at hit
        simpa only [BitVec.add_assoc] using hit
      have offIV : ¬ Within (destination first) (size first) p := by
        rw [ivDst, ilen]
        exact pointer_separate _ p 11120 47 6800 16 (by decide) (by decide) (.inr (by decide)) known
      have offList : ¬ Within (packetList (maskOut.readReg64 .x28)) 24 p := by
        rw [masked.scratchPtr, packetList]
        exact pointer_separate _ p 11120 47 6776 24 (by decide) (by decide) (.inr (by decide)) known
      exact (ivFrame p offIV).trans (iMemory ▸ listHeader_outside _ _ _ _ p offList)
    rw [unchanged]
    have output := masked.output
    rw [masked.maskPtr] at output
    exact output
  let second := called (maskedPrepared ivOut) copy
  have secondMemory : PacketMemory s second := ⟨ivOutMemory.stable, ivOutMemory.scratchPrefix, ivOutMemory.reads, ivOutMemory.writes, ivOutMemory.frame⟩
  have args2 := masked_args ivOut copy
  change second.pc = _ ∧ second.status = _ ∧ second.sp = _ ∧ second.mem = _ ∧ continuation second = _ ∧
    destination second = _ ∧ source second = _ ∧ size second = _ ∧ _ at args2
  obtain ⟨pc2, status2, sp2, mem2, ret2, dst2, src2, len2, slot2, _, _, scratch2⟩ := args2
  have maskSetupLive : (maskedPrepared ivOut).status = .Running := status2.trans ivRan.2.2
  obtain ⟨maskedSetup, maskedSetupRan, maskedSetupPC⟩ := fragment_execution (calls := calls) Fragment.prepareMasked ivOutPC
    (ivOutMemory.code entry.own) ((prepare_masked _).symm ▸ maskSetupLive)
  rw [prepare_masked _] at maskedSetupRan maskedSetupPC
  have maskedBL := call_execution Callee.copyMasked entry.relocated maskedSetupPC (ivOutMemory.code entry.own) maskSetupLive
  have returnMask : continuation second = s.pc + 188#64 := by rw [ret2, ivOutPC, BitVec.add_assoc]; rfl
  have sendWord : decode ((words calls)[47]!) = some (.logicalShift .W64 .ORR .x0 .xzr .x28 .LSL 0) := by
    change decode 0xaa1c03e0#32 = _
    decide +kernel
  have ⟨sendAlign, sendExec⟩ := CodeLoan.resume secondMemory entry.own ⟨47, by decide⟩ _ sendWord
  let maskSource := regionSlice (scratch s) 11120 47
  have maskFit : maskSource.Valid := regionSlice_valid _ _ _ entry.scratchLoan.valid (by change 11120 + 47 ≤ 65536; decide)
  have maskSrc : source second = maskSource.base := by
    rw [src2, ivOutMask]
    change (maskOutput (s.readReg64 .x0)) + 24#64 = _
    simp only [maskOutput, maskInput, BitVec.add_assoc]
    rfl
  have maskDst : destination second = s.readReg64 .x0 + BitVec.ofNat 64 6816 := by
    rw [dst2, ivOutDst]
    simp only [packet, packetList, BitVec.add_assoc]
    rfl
  have maskEntry : Discv5.Copy.ARM64.Entry second := packet_copy_entry secondMemory entry.stackLoan entry.scratchLoan
    entry.copyLoan pc2 (status2.trans ivRan.2.2) (sp2.trans ivOutSP) returnMask sendAlign sendExec afterMaskedOutside
    len2 maskDst maskSrc rfl (by decide) maskFit
    (fun p h => entry.scratchLoan.read p (regionSlice_inside _ _ _ entry.scratchLoan.valid
      (by change 11120 + 47 ≤ 65536; decide) p h)) (by
      intro p h
      exact Crypto.HMACSHA256.regionSlices_disjoint (scratch s) 6816 47 11120 47 entry.scratchLoan.valid
        (by decide) (by change 11120 + 47 ≤ 65536; decide) p ⟨h.2, h.1⟩)
  obtain ⟨out, maskedTrace, maskRan, _, finalPC, maskABI, _, _, _, maskFrame, _⟩ := linked_copy maskEntry
  have outMemory := secondMemory.copy entry.stackLoan entry.scratchStack maskEntry maskRan (fun p h => by
    rw [maskDst, len2] at h
    exact scratch_span s entry.scratchLoan (offset := 6816) (by decide) p h) (fun p h => by
    rw [maskDst, len2]
    apply pointer_separate _ p 0 24 6816 47 (by decide) (by decide) (.inl (by decide))
    simpa only [BitVec.add_zero] using h)
  have wire := copied_wire (ptr := packet + 24#64) maskEntry maskRan (by
    rw [dst2, ivOutDst, BitVec.add_assoc]; rfl) len2 (mem2 ▸ ivOutBytes) (by
      rw [src2, ivOutMask, mem2]; exact stillMasked)
  have header : (listHeader maskOut.mem packet 1304#64 63#64).read64 (packet + 16#64) = 63#64 :=
    (listHeader_words _ _ _ _).2.2
  have preserved : out.mem.read64 (packet + 16#64) = (listHeader maskOut.mem packet 1304#64 63#64).read64 (packet + 16#64) := by
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro i
    let p := packet + 16#64 + BitVec.ofNat 64 i.val
    have near : Within (s.readReg64 .x0 + BitVec.ofNat 64 6792) 8 p := by
      refine ⟨i.val, i.isLt, ?_⟩
      simp only [p, packet, packetList]
      rw [BitVec.add_assoc (s.readReg64 .x0) 6776#64 16#64]
      rfl
    have offMask : ¬ Within (destination second) (size second) p := by
      rw [maskDst, len2]
      exact pointer_separate _ p 6792 8 6816 47 (by decide) (by decide) (.inl (by decide)) near
    have offIV : ¬ Within (destination first) (size first) p := by
      rw [ivDst, ilen]
      exact pointer_separate _ p 6792 8 6800 16 (by decide) (by decide) (.inl (by decide)) near
    have memory := iMemory
    rw [masked.scratchPtr] at memory
    exact (maskFrame p offMask).trans ((congrArg (fun mem : Memory => mem.cells p) mem2).trans
      ((ivFrame p offIV).trans (congrArg (fun mem : Memory => mem.cells p) memory)))
  exact ⟨ivOut, out, ivSetup, _, ivTrace, maskedSetup, _, maskedTrace, prepRan, ivBL, ivRan,
    maskedSetupRan, maskedBL, maskRan, ⟨⟨finalPC.trans returnMask,
      (congrArg State.sp maskABI).trans (sp2.trans ivOutSP), maskRan.2.2,
      (copy_kept _ _ maskABI (r := 28#5) (by decide)).trans (scratch2.trans ivOutScratch),
      (copy_kept _ _ maskABI (r := 19#5) (by decide)).trans (slot2.trans ivOutSlot), outMemory, wire,
      preserved.trans header⟩, ivEntry, maskEntry⟩⟩

end Discv5.SendWhoareyou.ARM64
