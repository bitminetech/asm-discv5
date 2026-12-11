import ImportedProofs.Discv5MessageDecrypt.ARM64.Platform
import ImportedProofs.Discv5MessageDecrypt.ARM64.Prelude

namespace Discv5.MessageDecrypt.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked Crypto.Reference
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (EncodedByteList stackRegion regionSlice regionSlice_inside regionSlices_disjoint stackRegion_aligned)
open Crypto.AES128GCMAE.ARM64 (Readable Writable)

open Crypto.AES128CTR.ARM64 (RegisterFrame platformReserved)

set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

/-- The register and memory relation produced by the wrapper before OPEN. -/
structure StagedEntry (base gcm : BitVec 64) (initial cpu : State) (packet : ByteArray) (header : Header) : Prop where
  pc : cpu.pc = gcm
  link : cpu.readReg64 .lr = base + 156#64
  live : cpu.status = .Running
  stack : cpu.sp = privateStack initial
  key : cpu.readReg64 .x0 = initial.readReg64 .x1
  nonce : cpu.readReg64 .x1 = initial.readReg64 .x0 + 16#64
  sealed : cpu.readReg64 .x2 = privateStack initial
  associated : cpu.readReg64 .x3 = initial.readReg64 .x0 + 528#64
  message : cpu.readReg64 .x4 = initial.readReg64 .x3
  platform : RegisterFrame platformReserved initial cpu
  ciphertext : EncodedByteList cpu.mem (privateStack initial) (sealedList packet header)
  frame : ∀ p, ¬(wrapperStack initial).Contains p → cpu.mem.cells p = initial.mem.cells p
  saved : ∀ p, (saveBuffer initial).Contains p →
    cpu.mem.cells p = (Crypto.HMACSHA256.ARM64.frameMem initial 96#64).cells p

private theorem readable_after {base copy gcm calls s cpu events} {region : Region}
    (run : LinkedExecution (imageAt base copy gcm calls) s events cpu)
    (grant : Readable s.mem region) : Readable cpu.mem region :=
  ⟨grant.valid, fun p h => LinkedExecution.keeps_read run p 1 (grant.bytes p h)⟩

private theorem writable_after {base copy gcm calls s cpu events} {region : Region}
    (run : LinkedExecution (imageAt base copy gcm calls) s events cpu)
    (grant : Writable s.mem region) : Writable cpu.mem region :=
  ⟨readable_after run grant.toReadable, fun p h => LinkedExecution.keeps_write run p (grant.writes p h)⟩

private theorem stack_kept {base copy gcm calls s packet header key capacity cpu}
    (entry : Entry base copy gcm calls s packet header key capacity)
    (ready : StagedEntry base gcm s cpu packet.bytes header) (p : BitVec 64)
    (shared : (headerBuffer s).Contains p ∨ (keyBuffer s).Contains p ∨
      (packetBuffer s packet.size).Contains p ∨ (messageBuffer s capacity).Contains p) :
    cpu.mem.cells p = s.mem.cells p := by
  apply ready.frame
  intro owned
  rcases shared with hdr | keyMem | packetMem | output
  · exact (entry.exclusive p (.inl owned)) (.inl hdr)
  · exact (entry.exclusive p (.inl owned)) (.inr (.inl keyMem))
  · exact (entry.exclusive p (.inl owned)) (.inr (.inr (.inl packetMem)))
  · exact entry.stackMessage p ⟨owned, output⟩

theorem Entry.open_at_staged {base copy gcm calls s packet header key capacity cpu events}
    (entry : Entry base copy gcm calls s packet header key capacity)
    (ready : StagedEntry base gcm s cpu packet.bytes header)
    (run : LinkedExecution (imageAt base copy gcm calls) s events cpu) :
    OpenEntry gcm cpu packet.bytes header key capacity ∧
      ChildBorrow (parentScope base copy gcm s packet.size capacity) (openScope gcm cpu capacity) := by
  let aad := regionSlice (headerBuffer s) 528 536
  let nonce := regionSlice (headerBuffer s) 16 12
  have keyAddress : Crypto.AES128GCMAE.ARM64.keyBuffer cpu = keyBuffer s := by
    simp only [Crypto.AES128GCMAE.ARM64.keyBuffer, keyBuffer, ready.key]
  have nonceAddress : Crypto.AES128GCMAE.ARM64.ivBuffer cpu = nonce := by
    simp only [Crypto.AES128GCMAE.ARM64.ivBuffer, nonce, regionSlice, headerBuffer, ready.nonce]
  have aadAddress : Crypto.AES128GCMAE.ARM64.aadBuffer cpu 536 = aad := by
    simp only [Crypto.AES128GCMAE.ARM64.aadBuffer, aad, regionSlice, headerBuffer, ready.associated]
  have sealedAddress : Crypto.AES128GCMAE.ARM64.inputBuffer cpu 1304 = sealedBuffer s := by
    simp only [Crypto.AES128GCMAE.ARM64.inputBuffer, sealedBuffer, ready.sealed]
  have outputAddress : Crypto.AES128GCMAE.ARM64.outputBuffer cpu capacity = messageBuffer s capacity := by
    simp only [Crypto.AES128GCMAE.ARM64.outputBuffer, messageBuffer, ready.message]
  have stackAddress : Crypto.AES128GCMAE.ARM64.callStack cpu = childStack s := by
    simp only [Crypto.AES128GCMAE.ARM64.callStack, childStack, ready.stack]
  have headerFit : 528 + 536 ≤ (headerBuffer s).bytes := show 528 + 536 ≤ 1064 by decide
  have nonceFit : 16 + 12 ≤ (headerBuffer s).bytes := show 16 + 12 ≤ 1064 by decide
  have stackFit : 0 + 1536 ≤ (wrapperStack s).bytes := show 0 + 1536 ≤ 2944 by decide
  have sealedFit : 1536 + 1304 ≤ (wrapperStack s).bytes := show 1536 + 1304 ≤ 2944 by decide
  have inHeader (p : BitVec 64) (h : aad.Contains p) : (headerBuffer s).Contains p :=
    regionSlice_inside _ _ _ entry.headerAccess.valid headerFit _ h
  have inNonce (p : BitVec 64) (h : nonce.Contains p) : (headerBuffer s).Contains p :=
    regionSlice_inside _ _ _ entry.headerAccess.valid nonceFit _ h
  have inStack (p : BitVec 64) (h : (childStack s).Contains p) : (wrapperStack s).Contains p :=
    regionSlice_inside _ _ _ entry.stackAccess.valid stackFit _ (child_stack_first s ▸ h)
  have inSealed (p : BitVec 64) (h : (sealedBuffer s).Contains p) : (wrapperStack s).Contains p :=
    regionSlice_inside _ _ _ entry.stackAccess.valid sealedFit _ (sealed_buffer_middle s ▸ h)
  have childExclusive (p : BitVec 64) (h : (openScope gcm cpu capacity).exclusive p) :
      (parentScope base copy gcm s packet.size capacity).exclusive p := by
    change (Crypto.AES128GCMAE.ARM64.callStack cpu).Contains p ∨
      (Crypto.AES128GCMAE.ARM64.outputBuffer cpu capacity).Contains p at h
    rw [stackAddress, outputAddress] at h
    exact h.elim (fun st => .inl (inStack p st)) Or.inr
  have held (p : BitVec 64) (hit : (openScope gcm cpu capacity).protected p) :
      (parentScope base copy gcm s packet.size capacity).protected p := by
    rcases hit with shared | owned
    · rcases shared with k | n | c | a | code
      · exact .inl (.inr (.inl (keyAddress ▸ k)))
      · exact .inl (.inl (inNonce p (nonceAddress ▸ n)))
      · exact .inr (.inl (inSealed p (sealedAddress ▸ c)))
      · exact .inl (.inl (inHeader p (aadAddress ▸ a)))
      · exact .inl (.inr (.inr (.inr (.inr (.inr code)))))
    · exact .inr (childExclusive p owned)
  have separate (p : BitVec 64) (owned : (openScope gcm cpu capacity).exclusive p) :
      ¬(openScope gcm cpu capacity).shared p := by
    have parent := entry.exclusive p (childExclusive p owned)
    intro hit
    rcases hit with k | n | c | a | code
    · exact parent (.inr (.inl (keyAddress ▸ k)))
    · exact parent (.inl (inNonce p (nonceAddress ▸ n)))
    · change (Crypto.AES128GCMAE.ARM64.callStack cpu).Contains p ∨
        (Crypto.AES128GCMAE.ARM64.outputBuffer cpu capacity).Contains p at owned
      rw [stackAddress, outputAddress] at owned
      have sealedMem : (sealedBuffer s).Contains p := sealedAddress ▸ c
      rcases owned with stack | output
      · have apart := regionSlices_disjoint (wrapperStack s) 0 1536 1536 1304 entry.stackAccess.valid
          (by decide) (show 1536 + 1304 ≤ 2944 by decide)
        exact apart p ⟨child_stack_first s ▸ stack, sealed_buffer_middle s ▸ sealedMem⟩
      · exact entry.stackMessage p ⟨inSealed p sealedMem, output⟩
    · exact parent (.inl (inHeader p (aadAddress ▸ a)))
    · exact parent (.inr (.inr (.inr (.inr (.inr code)))))
  have stackAvailable : 1536 ≤ cpu.sp.toNat := by
    have available := entry.stackAvailable
    rw [ready.stack, privateStack, BitVec.toNat_sub_of_le (by change 1408 ≤ s.sp.toNat; omega)]
    change 1536 ≤ s.sp.toNat - 1408
    omega
  have stackAligned : cpu.sp.toNat % 16 = 0 := by
    rw [ready.stack]
    exact stackRegion_aligned s.sp 1408 entry.stackAligned (by decide) (by have := entry.stackAvailable; omega)
  have linkAligned : (cpu.readReg64 .lr).toNat % 4 = 0 := by
    have baseAligned : base.toNat % 4 = 0 := (codeLoaded_iff.mp entry.wrapperImage).1
    rw [ready.link, BitVec.toNat_add]
    change ((base.toNat + 156) % 2^64) % 4 = 0
    omega
  refine ⟨?_, ⟨held, childExclusive⟩⟩
  refine {
    matched := entry.matched
    pc := ready.pc
    live := ready.live
    images := ⟨run.keeps_code entry.openImages.wrapper, fun r => run.keeps_code (entry.openImages.aes r),
      run.keeps_code entry.openImages.literals, run.keeps_code entry.openImages.hash⟩
    sealedEncoding := ?_
    aadEncoding := ?_
    keyEncoding := ?_
    ivEncoding := ?_
    keyAccess := keyAddress.symm ▸ readable_after run entry.keyAccess
    ivAccess := nonceAddress.symm ▸ readable_after run (Readable.slice entry.headerAccess _ _ nonceFit)
    sealedAccess := ?_
    aadAccess := aadAddress.symm ▸ readable_after run (Readable.slice entry.headerAccess _ _ headerFit)
    outputAccess := outputAddress.symm ▸ writable_after run entry.messageAccess
    stackAccess := ?_
    headers := entry.readableSizeField
    capacityField := ?_
    stackAvailable := stackAvailable
    stackAligned := stackAligned
    linkAligned := linkAligned
    stackOutput := ?_
    separate := separate }
  · rw [sealedAddress]
    exact ready.ciphertext
  · rw [aadAddress]
    have grant := Readable.slice entry.headerAccess 528 536 headerFit
    exact entry.aadEncoding.preserved entry.matched.layouts.1 (Nat.le_refl 536) grant.valid
      (fun p h => stack_kept entry ready p (.inl (inHeader p h)))
  · intro i
    rw [keyAddress]
    let p := (keyBuffer s).base + BitVec.ofNat 64 i.val
    have fits : i.val < (keyBuffer s).bytes := i.isLt
    have inside := caller_region_contains_offset (keyBuffer s) entry.keyAccess.valid i.val fits
    exact (read8_of_cell p (stack_kept entry ready p (.inr (.inl inside)))).trans (entry.keyEncoding i)
  · intro i
    rw [nonceAddress]
    let p := nonce.base + BitVec.ofNat 64 i.val
    have grant := Readable.slice entry.headerAccess 16 12 nonceFit
    have fits : i.val < nonce.bytes := i.isLt
    have inside := caller_region_contains_offset nonce grant.valid i.val fits
    exact (read8_of_cell p (stack_kept entry ready p (.inl (inNonce p inside)))).trans (entry.nonceEncoding i)
  · rw [sealedAddress, sealed_buffer_middle]
    exact readable_after run (Readable.slice entry.stackAccess.toReadable _ _ sealedFit)
  · rw [stackAddress, child_stack_first]
    exact writable_after run (Writable.slice entry.stackAccess _ _ stackFit)
  · have word : cpu.mem.read64 (cpu.readReg64 .x4) = s.mem.read64 (messageBuffer s capacity).base := by
      rw [ready.message]
      apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
      intro j
      have edge := entry.readableSizeField
      have fits : j.val < (messageBuffer s capacity).bytes := by change j.val < capacity; have := j.isLt; omega
      have inside := caller_region_contains_offset (messageBuffer s capacity) entry.messageAccess.valid j.val fits
      exact stack_kept entry ready _ (.inr (.inr (.inr inside)))
    change (cpu.mem.read64 (cpu.readReg64 .x4)).toNat = _
    rw [word, entry.capacityField]
  · rw [stackAddress, outputAddress]
    exact fun p h => entry.stackMessage p ⟨inStack p h.1, h.2⟩

end Discv5.MessageDecrypt.ARM64
