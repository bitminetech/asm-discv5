import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentOpenGeometry

namespace Discv5.MessageDecrypt.RISCV64
open Crypto.RISCV64 (Addr CPU Reg)
open Crypto.Reference (AES128Key ByteList)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.AES128GCMAD.RISCV64 (Readable Writable Code instructions wrapperRegion hashRegion cipherRegion
  aesBase hashBase constantRegion ivBuffer inputBuffer aadBuffer outputBuffer callStack callScope)
open Crypto.AES128GCMAE.RISCV64 (wrapperPC wrapperOutputCapacity)
open Crypto.AES128CTR.RISCV64 (CtrRoutine CtrCodeLoaded CtrLiteralsLoaded literalAddress)
open Crypto.Keccak256 (byteLength)
open Discv5.Hash.RISCV64 (LinkedImage)

set_option maxRecDepth 14000
set_option maxHeartbeats 5000000

structure GCMReached (linked : LinkedImage) (cpu : CPU) (packet : ByteList)
    (header : Header) (key : AES128Key) (capacity : Nat) : Prop where
  wrapperCode : Code (gcmBase linked) cpu
  hashCode : AES128GHASH.RV64.loaded (hashBase (gcmBase linked)) cpu
  cipherCode : CtrCodeLoaded (aesBase (gcmBase linked)) cpu.mem
  constants : CtrLiteralsLoaded (aesBase (gcmBase linked)) cpu.mem
  wrapperExec : cpu.mem.canExec (gcmBase linked) (byteLength instructions + 2) = true
  hashExec : cpu.mem.canExec (hashBase (gcmBase linked)) (byteLength AES128GHASH.RV64.imageBytes + 2) = true
  cipherExec : ∀ r : CtrRoutine,
    cpu.mem.canExec (r.address (aesBase (gcmBase linked))) (byteLength r.bytes + 2) = true
  key : ∀ i : Fin 16, cpu.mem.read8 ((Crypto.AES128GCMAD.RISCV64.keyBuffer cpu).base +
    BitVec.ofNat 64 i.val) = key[i].toBitVec
  nonce : ∀ i : Fin 12, cpu.mem.read8 ((ivBuffer cpu).base + BitVec.ofNat 64 i.val) = header.nonce[i].toBitVec
  sealed : EncodedByteList cpu.mem (inputBuffer cpu 1304).base (sealedList packet.bytes header)
  aad : EncodedByteList cpu.mem (aadBuffer cpu 536).base (associatedList header)
  capacityValue : (wrapperOutputCapacity cpu).toNat = capacity
  keyAccess : Readable cpu.mem (Crypto.AES128GCMAD.RISCV64.keyBuffer cpu)
  nonceAccess : Readable cpu.mem (ivBuffer cpu)
  sealedAccess : Readable cpu.mem (inputBuffer cpu 1304)
  aadAccess : Readable cpu.mem (aadBuffer cpu 536)
  outputAccess : Writable cpu.mem (outputBuffer cpu capacity)
  stackAccess : Writable cpu.mem (callStack cpu)
  constantAccess : Readable cpu.mem (constantRegion (aesBase (gcmBase linked)))
  constantAligned : (constantRegion (aesBase (gcmBase linked))).base.toNat % 8 = 2

noncomputable abbrev borrowedOpenCPU (linked : LinkedImage) (cpu : CPU) (capacity : Nat) : CPU :=
  childView (gcmLoan linked cpu capacity) cpu

theorem open_prepared {linked : LinkedImage} {s cpu : CPU} {packet : ByteList}
    {header : Header} {key : AES128Key} {capacity : Nat}
    (entry : ParentEntry linked s packet header key capacity) (regs : OpenRegisters linked s cpu)
    (ready : GCMReached linked cpu packet header key capacity) :
    ∃ call : Open.Invocation (gcmBase linked),
      call.cpu = borrowedOpenCPU linked cpu capacity ∧ call.inputExtent = 1304 ∧ call.aadExtent = 536 ∧
      call.outputExtent = capacity ∧ call.key = key ∧ call.iv = header.nonce ∧
      call.sealed = sealedList packet.bytes header ∧ call.associated = associatedList header := by
  let scope := gcmLoan linked cpu capacity
  let model := borrowedOpenCPU linked cpu capacity
  have scopeEq : callScope (gcmBase linked) model 1304 536 capacity = scope := rfl
  obtain ⟨_, _, separate, apart⟩ := child_scope_geometry entry regs
  obtain ⟨wrapperFit, hashFit, cipherFit⟩ := gcm_scope_fits linked
  have wrapperHeld (p : Addr) (h : (wrapperRegion (gcmBase linked)).Contains p) : scope.protected p :=
    .inl (.inr (.inr (.inr (.inr (.inl h)))))
  have hashHeld (p : Addr) (h : (hashRegion (gcmBase linked)).Contains p) : scope.protected p :=
    .inl (.inr (.inr (.inr (.inr (.inr (.inl h))))))
  have cipherHeld (r : CtrRoutine) (p : Addr) (h : (cipherRegion (gcmBase linked) r).Contains p) :
      scope.protected p :=
    .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨r, h⟩)))))))
  have constantsHeld (p : Addr) (h : (constantRegion (aesBase (gcmBase linked))).Contains p) :
      scope.protected p :=
    .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))
  have alignedStack : (cpu.reg 2#5).toNat % 16 = 0 := regs.sp ▸ private_stack_aligned entry
  have keyAlign := entry.aligned 11#5 (by simp)
  have headerAlign := entry.aligned 10#5 (by simp)
  have outputAlign := entry.aligned 13#5 (by simp)
  refine ⟨{
    cpu := model
    inputExtent := 1304
    aadExtent := 536
    outputExtent := capacity
    key := key
    iv := header.nonce
    sealed := sealedList packet.bytes header
    associated := associatedList header
    pc := by change cpu.pc = _; rw [regs.pc, wrapperPC]; simp
    aligned := by cases linked <;> decide +kernel
    link := by change (cpu.reg 1#5).toNat % 2 = 0; rw [regs.link]; cases linked <;> decide +kernel
    wrapperCode := ready.wrapperCode
    cipherCode := ?_
    hashCode := ready.hashCode
    constants := ?_
    wrapperExec := child_executable ready.wrapperExec (fun i fit =>
      wrapperHeld _ (caller_region_contains_offset _ wrapperFit i fit))
    cipherExec := fun r => child_executable (ready.cipherExec r) (fun i fit =>
      cipherHeld r _ (caller_region_contains_offset _ (cipherFit r) i fit))
    hashExec := child_executable ready.hashExec (fun i fit =>
      hashHeld _ (caller_region_contains_offset _ hashFit i fit))
    wrapperValid := wrapperFit
    cipherValid := cipherFit
    hashValid := hashFit
    inputLayout := entry.matched.layouts.2
    aadLayout := entry.matched.layouts.1
    inputSize := by change 1304 ≤ 1304; decide
    aadSize := by change 536 ≤ 536; decide
    inputEncoding := child_encoded ready.sealed
    aadEncoding := child_encoded ready.aad
    keyEncoding := ready.key
    ivEncoding := ready.nonce
    keyAccess := child_readable ready.keyAccess (fun _ h => .inl (.inl h))
    ivAccess := child_readable ready.nonceAccess (fun _ h => .inl (.inr (.inl h)))
    inputAccess := child_readable ready.sealedAccess (fun _ h => .inl (.inr (.inr (.inl h))))
    aadAccess := child_readable ready.aadAccess (fun _ h => .inl (.inr (.inr (.inr (.inl h)))))
    outputAccess := child_writable ready.outputAccess (fun _ h => .inr h)
    stackAccess := child_writable ready.stackAccess (fun _ h => .inl h)
    constantAligned := ready.constantAligned
    constantAccess := child_readable ready.constantAccess constantsHeld
    keyAligned := by change (cpu.reg 10#5).toNat % 8 = 0; rw [regs.key]; exact keyAlign
    ivAligned := by change (cpu.reg 11#5).toNat % 8 = 0; rw [regs.nonce]; exact aligned_add_eight _ _ headerAlign (by decide)
    inputAligned := by
      change (cpu.reg 12#5).toNat % 8 = 0
      rw [regs.sealed, (stack_geometry s).2.1]
      apply aligned_add_eight
      · rw [← regs.sp]
        omega
      · decide
    aadAligned := by change (cpu.reg 13#5).toNat % 8 = 0; rw [regs.aad]; exact aligned_add_eight _ _ headerAlign (by decide)
    outputAligned := by change (cpu.reg 14#5).toNat % 8 = 0; rw [regs.message]; exact outputAlign
    headers := entry.readableSizeField
    capacity := by change (wrapperOutputCapacity cpu).toNat ≤ _; rw [ready.capacityValue]
    stackAvailable := by
      change 1600 ≤ (cpu.reg 2#5).toNat
      rw [regs.sp, privateStack, BitVec.toNat_sub_of_le]
      · change 1600 ≤ (s.reg 2).toNat - 1424
        have := entry.stackAvailable
        omega
      · change 1424 ≤ (s.reg 2).toNat
        have := entry.stackAvailable
        omega
    stackAligned := alignedStack
    stackOutput := apart
    separate := scopeEq ▸ separate
    permissions := scopeEq ▸ child_scoped scope cpu }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · refine ⟨ready.cipherCode.bytes, ?_⟩
    intro r i fit
    exact child_code_readonly _ (cipherHeld r _ (caller_region_contains_offset _ (cipherFit r) i (by change i < byteLength r.bytes + 2; omega)))
      (ready.cipherCode.readOnly r i fit)
  · refine ⟨ready.constants.bytes, ?_⟩
    intro i
    have hit : (constantRegion (aesBase (gcmBase linked))).Contains (literalAddress (aesBase (gcmBase linked)) i) := by
      simpa [constantRegion, literalAddress] using
        (caller_region_contains_offset _ ready.constantAccess.valid i.val i.isLt)
    exact child_code_readonly _ (constantsHeld _ hit) (ready.constants.immutable i)

#print axioms open_prepared
end Discv5.MessageDecrypt.RISCV64
