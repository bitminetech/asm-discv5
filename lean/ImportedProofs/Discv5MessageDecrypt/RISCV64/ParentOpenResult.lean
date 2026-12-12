import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentResult

namespace Discv5.MessageDecrypt.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Reference (AES128Key ByteList gcmAD)
open Crypto.HMACSHA256 (EncodedByteList regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.AES128GCMAD.RISCV64 (callStack outputBuffer)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerPlatform PeerLocalPath PeerWrite SamePermission)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem gcm_result_sanity {key : AES128Key} {iv : Crypto.Reference.GcmIv} {sealed aad : ByteList}
    {capacity : Nat} :
    let result := gcmAD key iv sealed aad capacity
    (result.1 = 0 → 24 + (sealed.bytes.size - 16) ≤ capacity) ∧
    (result.2 = none → result.1 ≠ 0) := by
  unfold gcmAD
  dsimp only
  split
  · exact ⟨by omega, by omega⟩
  · split
    · exact ⟨by omega, by omega⟩
    · rename_i room
      split
      · exact ⟨by omega, by intros; contradiction⟩
      · exact ⟨by omega, by omega⟩

structure OpenPost (linked : LinkedImage) (s out : CPU) (packet : ByteList)
    (header : Header) (key : AES128Key) (capacity : Nat) : Prop where
  statusPath : GuardPath linked out (statusSites linked out) (translateNative out)
  ready : ReturnReady linked s (restoreRights s (translateNative out))
  status : (translateNative out).reg 10#5 = BitVec.ofNat 64 (openMessage packet.bytes header key capacity).1
  value : ∀ v, (openMessage packet.bytes header key capacity).2 = some v →
    v.WellFormed ∧ v.size ≤ capacity ∧ EncodedByteList out.mem (messageBuffer s capacity).base v
  frame : ∀ p, (parentScope linked s packet capacity).protected p → ¬(wrapperStack s).Contains p →
    (¬(messageBuffer s capacity).Contains p ∨ (openMessage packet.bytes header key capacity).2 = none) →
    out.mem.read8 p = s.mem.read8 p

theorem open_result {linked : LinkedImage} {s cpu model out : CPU} {packet : ByteList} {header : Header}
    {key : AES128Key} {capacity : Nat} (entry : ParentEntry linked s packet header key capacity)
    (enough : 17 ≤ (sealed packet.bytes header).size) (regs : OpenRegisters linked s cpu)
    (saves : ∀ p, (saveBuffer s).Contains p → cpu.mem.read8 p = (saveMemory s).read8 p)
    (outside : ∀ p, ¬(wrapperStack s).Contains p → cpu.mem.read8 p = s.mem.read8 p)
    (reserved : ∀ r, r = 3#5 ∨ r = 4#5 → cpu.reg r = s.reg r)
    (call : Open.Invocation (gcmBase linked))
    (exactCPU : call.cpu = borrowedOpenCPU linked cpu capacity)
    (output : call.outputExtent = capacity) (sealedValue : call.sealed = sealedList packet.bytes header)
    (ref : call.reference = gcmAD key header.nonce (sealedList packet.bytes header) (associatedList header) capacity)
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {m final : RegisterMachine}
    (result : Open.UserOpenResult call layout ordinary m final model)
    (exactOut : out = restoreRights cpu model) (permission : SamePermission s out)
    (frame : ∀ p, (parentScope linked s packet capacity).protected p → ¬(callStack call.cpu).Contains p →
      ¬call.written.Contains p → out.mem.read8 p = cpu.mem.read8 p) :
    OpenPost linked s out packet header key capacity := by
  have openRef : openMessage packet.bytes header key capacity = translateStatus call.reference :=
    (openMessage_callee key capacity (entry.matched.valid_sealed_guard enough)).trans (congrArg _ ref.symm)
  have pair : (openMessage packet.bytes header key capacity).2 = call.reference.2 := by
    rw [openRef]
    unfold translateStatus
    split <;> rfl
  obtain ⟨_, _, _, _, outputRegion, stackRegion⟩ := open_register_regions (capacity := capacity) regs
  have outRegion : outputBuffer call.cpu call.outputExtent = messageBuffer s capacity := by
    rw [output, exactCPU]
    exact outputRegion
  have stack : callStack call.cpu = Crypto.HMACSHA256.regionSlice (wrapperStack s) 0 1600 := by
    rw [exactCPU]
    exact stackRegion
  have noStack (p : Addr) (off : ¬(wrapperStack s).Contains p) : ¬(callStack call.cpu).Contains p := by
    rw [stack]
    exact fun hit => off (regionSlice_inside _ 0 1600 entry.stackAccess.valid (by change _ ≤ 3024; decide) p hit)
  have sane := gcm_result_sanity (key := key) (iv := header.nonce) (sealed := sealedList packet.bytes header)
    (aad := associatedList header) (capacity := capacity)
  have writes (p : Addr) (hit : call.written.Contains p) : (messageBuffer s capacity).Contains p := by
    unfold Open.Invocation.written at hit
    rw [outRegion, ref, sealedValue] at hit
    split at hit
    next yes =>
      exact regionSlice_inside _ 8 _ entry.messageAccess.valid (by have room := sane.1 yes; change 24 + ((sealed packet.bytes header).size - 16) ≤ capacity at room; change 8 + (16 + ((sealed packet.bytes header).size - 16)) ≤ capacity; omega) p hit
    next no =>
      exact False.elim (by have bad := hit.2; change p.toNat < _ + 0 at bad; have low := hit.1; omega)
  have noWrites (h : (openMessage packet.bytes header key capacity).2 = none) (p : Addr) :
      ¬call.written.Contains p := by
    rw [pair, ref] at h
    unfold Open.Invocation.written
    rw [ref, if_neg (sane.2 h)]
    intro bad
    have lo := bad.1
    have hi := bad.2
    change p.toNat < _ + 0 at hi
    omega
  have outer (p : Addr) (held : (parentScope linked s packet capacity).protected p)
      (off : ¬(wrapperStack s).Contains p)
      (w : ¬(messageBuffer s capacity).Contains p ∨ (openMessage packet.bytes header key capacity).2 = none) :=
    (frame p held (noStack p off) (fun hit => w.elim (fun ho => ho (writes p hit))
      (fun h => noWrites h p hit))).trans (outside p off)
  have image : WrapperLoaded linked (wrappedAddress linked) out.mem := by
    intro i fit
    have atCode := caller_region_contains_offset (wrapperCode linked) (wrapper_fits linked) i
      (by change i < extent; rw [image_extent] at fit; exact fit)
    let p := wrappedAddress linked + BitVec.ofNat 64 i
    have shared : (parentScope linked s packet capacity).shared p := .inr (.inr (.inr (.inl atCode)))
    have stable := outer p (.inl shared) (fun hit => entry.exclusive p (.inl hit) shared)
      (.inl (fun hit => entry.exclusive p (.inr hit) shared))
    exact stable.trans (entry.loaded i fit)
  have x : out.mem.canExec (wrappedAddress linked) extent = true :=
    (Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm permission (·.x) _ _).symm.trans entry.executable
  have pc : out.pc = wrappedAddress linked + 124#64 := by
    rw [exactOut]
    exact result.returned.trans (by rw [exactCPU]; exact regs.link.trans (by cases linked <;> rfl))
  have ⟨next, status, mem, sp⟩ := translate_native_fields out
  refine ⟨translate_native_path pc image x, ⟨?_, ?_, ?_, ?_, restore_permission s _, restore_lazy s _, ?_, ?_⟩, ?_, ?_, outer⟩
  · change (translateNative out).pc = _
    rw [next, pc, BitVec.add_assoc]
    rfl
  · change (translateNative out).reg 2#5 = _
    rw [sp, exactOut]
    exact result.stack.trans (by rw [exactCPU]; exact regs.sp)
  · intro i hi
    change (translateNative out).mem.read8 _ = _
    rw [mem]
    exact image i hi
  · exact (Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (restore_permission s _) (·.x) _ _).symm.trans entry.executable
  · intro p hit
    change (translateNative out).mem.read8 p = _
    rw [mem]
    have held : (parentScope linked s packet capacity).protected p :=
      .inr (.inl (regionSlice_inside _ 1600 104 entry.stackAccess.valid (by change _ ≤ 3024; decide) p hit))
    have apart := regionSlices_disjoint (wrapperStack s) 0 1600 1600 104 entry.stackAccess.valid (by decide) (by change 1600 + 104 ≤ 3024; decide)
    exact (frame p held (fun h => apart p ⟨stack ▸ h, hit⟩)
      (fun h => entry.stackMessage p ⟨by exact regionSlice_inside _ 1600 104 entry.stackAccess.valid (by change _ ≤ 3024; decide) p hit, writes p h⟩)).trans (saves p hit)
  · intro r h
    change (translateNative out).reg r = _
    rw [translate_native_platform out r h, exactOut]
    exact (result.platform r h).trans (by rw [exactCPU]; exact reserved r h)
  · rw [openRef]
    apply translated_status (by rw [ref]; exact gcm_status_lt)
    exact exactOut.symm ▸ result.status
  · intro v h
    rw [pair] at h
    obtain ⟨well, len, enc⟩ := result.output v h
    rw [outRegion] at enc
    rw [output] at len
    exact ⟨well, len, ⟨exactOut.symm ▸ enc.size, exactOut.symm ▸ enc.offset,
      exactOut.symm ▸ enc.count, exactOut.symm ▸ enc.bytes⟩⟩

#print axioms open_result
end Discv5.MessageDecrypt.RISCV64
