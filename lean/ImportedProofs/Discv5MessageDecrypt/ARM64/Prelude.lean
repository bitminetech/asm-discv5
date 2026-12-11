import ImportedProofs.Discv5MessageDecrypt.ARM64.Trace
import ImportedProofs.Discv5MessageDecrypt.ARM64.Layout
import ImportedProofs.Discv5MessageDecrypt.ARM64.ControlFlow
import ImportedProofs.Discv5MessageDecrypt.ARM64.GuardDomain

namespace Discv5.MessageDecrypt.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked Crypto.Reference
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_inside stackRegion_aligned)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canRead writeWords_outside read64_eq_of_cells)

set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

theorem save_keeps_other_cells (s : State) (valid : (saveBuffer s).Valid) (p : BitVec 64)
    (outside : ¬(saveBuffer s).Contains p) : (frameMem s 96#64).cells p = s.mem.cells p := by
  apply writeWords_outside
  change 96 ≤ (p - (saveBuffer s).base).toNat
  by_contra! close
  exact outside ((address_reconstruct (saveBuffer s).base p) ▸
    caller_region_contains_offset (saveBuffer s) valid _ close)

theorem stack_alignment {sp : BitVec 64} (aligned : sp.toNat % 16 = 0) : sp &&& 15#64 = 0#64 := by
  apply BitVec.toNat_inj.mp
  change sp.toNat &&& 15 = 0
  rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact aligned

theorem Entry.save_inside {base copy gcm calls s packet header key capacity}
    (entry : Entry base copy gcm calls s packet header key capacity) (p : BitVec 64)
    (inside : (saveBuffer s).Contains p) : (wrapperStack s).Contains p := by
  rw [save_buffer_last] at inside
  exact regionSlice_inside _ 2848 96 entry.stackAccess.valid (show 2848 + 96 ≤ 2944 by decide) p inside

theorem Entry.save_grants {base copy gcm calls s packet header key capacity}
    (entry : Entry base copy gcm calls s packet header key capacity) :
    s.spAligned = true ∧ (s.sp - 96#64) &&& 15#64 = 0#64 ∧
      (∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) ∧
      (∀ i : Fin 12, (frameMem s 96#64).canRead
        (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) := by
  have saves := Writable.slice entry.stackAccess 2848 96 (show 2848 + 96 ≤ 2944 by decide)
  rw [← save_buffer_last] at saves
  have available : 96 ≤ s.sp.toNat := by have := entry.stackAvailable; omega
  have aligned := stackRegion_aligned s.sp 96 entry.stackAligned (by decide) available
  refine ⟨beq_iff_eq.mpr (stack_alignment entry.stackAligned), stack_alignment aligned, ?_, ?_⟩
  · intro i
    exact caller_region_write _ _ saves.valid saves.writes _ _ (by change 8 * i.val + 8 ≤ 96; have := i.isLt; omega)
  · intro i
    apply writeWords_canRead
    exact caller_region_read _ _ saves.valid saves.toReadable.bytes _ _ (by change 8 * i.val + 8 ≤ 96; have := i.isLt; omega)

theorem Entry.readCountFields {base copy gcm calls s packet header key capacity}
    (entry : Entry base copy gcm calls s packet header key capacity) :
    (frameMem s 96#64).canRead (headerCountAddress s) 8 = true ∧
    (frameMem s 96#64).canRead (packetCountAddress s) 8 = true ∧
    ((frameMem s 96#64).read64 (headerCountAddress s)).toNat = header.associated.size ∧
    ((frameMem s 96#64).read64 (packetCountAddress s)).toNat = packet.bytes.size := by
  have headerBytes : (headerBuffer s).bytes = 1064 := rfl
  obtain ⟨minimum, _, _, _⟩ := entry.packetLayout
  have packetBytes : 24 ≤ (packetBuffer s packet.size).bytes := by
    have := entry.packetLayout.2.2.1
    change 24 ≤ packet.size
    omega
  have readHeader : s.mem.canRead (headerCountAddress s) 8 = true :=
    caller_region_read _ _ entry.headerAccess.valid entry.headerAccess.bytes 544 8 (by omega)
  have readPacket : s.mem.canRead (packetCountAddress s) 8 = true :=
    caller_region_read _ _ entry.packetAccess.valid entry.packetAccess.bytes 16 8 (by omega)
  have saved := Writable.slice entry.stackAccess 2848 96 (show 2848 + 96 ≤ 2944 by decide)
  rw [← save_buffer_last] at saved
  have headerStayed : (frameMem s 96#64).read64 (headerCountAddress s) =
      s.mem.read64 (headerCountAddress s) := by
    apply read64_eq_of_cells
    intro i
    apply save_keeps_other_cells _ saved.valid
    intro touched
    have near := caller_region_contains_offset (headerBuffer s) entry.headerAccess.valid
      (544 + i.val) (by have := i.isLt; omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at near
    exact (entry.exclusive _ (.inl (entry.save_inside _ touched))) (.inl near)
  have packetStayed : (frameMem s 96#64).read64 (packetCountAddress s) =
      s.mem.read64 (packetCountAddress s) := by
    apply read64_eq_of_cells
    intro i
    apply save_keeps_other_cells _ saved.valid
    intro touched
    have near := caller_region_contains_offset (packetBuffer s packet.size) entry.packetAccess.valid
      (16 + i.val) (by have := i.isLt; omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at near
    exact (entry.exclusive _ (.inl (entry.save_inside _ touched))) (.inr (.inr (.inl near)))
  have countHeader : s.mem.read64 (headerCountAddress s) = BitVec.ofNat 64 header.associated.size := by
    have value := entry.aadEncoding.count
    change s.mem.read64 (s.readReg64 .x0 + 528#64 + 16#64) = _ at value
    rw [BitVec.add_assoc] at value
    exact value
  have countPacket : s.mem.read64 (packetCountAddress s) = BitVec.ofNat 64 packet.bytes.size :=
    entry.packetEncoding.count
  obtain ⟨_, _, decoded⟩ := entry.matched
  have hBound : header.associated.size < 2^64 := by have := decoded.associated_bounds.2.1; omega
  have pBound : packet.bytes.size < 2^64 := by have := decoded.packetMax; omega
  refine ⟨writeWords_canRead _ _ _ _ _ _ readHeader, writeWords_canRead _ _ _ _ _ _ readPacket, ?_, ?_⟩
  · rw [headerStayed, countHeader, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBound]
  · rw [packetStayed, countPacket, BitVec.toNat_ofNat, Nat.mod_eq_of_lt pBound]

def preludeTrace (s : State) : List InstructionObservation :=
  setupTrace s.pc s.sp (s.readReg64 .x0) (s.readReg64 .x2) ++ guardEvents (startGuard s)

theorem Entry.prelude {base copy gcm calls s packet header key capacity}
    (entry : Entry base copy gcm calls s packet header key capacity) :
    let guard := startGuard s
    let ready := executeGuard guard
    ∃ events, LinkedExecution (imageAt base copy gcm calls) s events ready ∧
      events.length ≤ 22 ∧ ready.mem = frameMem s 96#64 ∧ ready.sp = privateStack s ∧
      ready.status = .Running ∧ ready.readReg64 .x24 = BitVec.ofNat 64 (sealed packet.bytes header).size ∧
      ready.pc = (if (sealed packet.bytes header).size < 17 then base + 168#64 else base + 88#64) ∧
      events = preludeTrace s := by
  obtain ⟨aligned, frameAligned, writable, _⟩ := entry.save_grants
  obtain ⟨rdHeader, rdPacket, headerCount, packetCount⟩ := entry.readCountFields
  have setup := setup_effect s aligned frameAligned writable rdHeader rdPacket
  have setupLive : (runDecoded setupInstructions s).status = .Running := by
    rw [setup]
    exact entry.live
  have setupNative := wrapper_observed_fragment (copy := copy) (gcm := gcm)
    (setup_checked calls) (by simpa using entry.pc) entry.wrapperImage setupLive
  rw [setup] at setupNative
  let guard := startGuard s
  have guardPC : guard.pc = base + 60#64 := by
    change s.pc + 60#64 = _
    rw [entry.pc]
  obtain ⟨guardTrace, guarded, guardSize, exactGuard⟩ := guard_observed (copy := copy) (gcm := gcm) guardPC
    (setupNative.keeps_code entry.wrapperImage) (show guard.status = .Running from entry.live)
  obtain ⟨_, _, decoded⟩ := entry.matched
  obtain ⟨sealedSize, _, path⟩ :=
    guard_uses_decoded_sealed_count decoded guard packetCount headerCount
  have final := executeGuard_result guard
  refine ⟨_, setupNative.append guarded, ?_, final.2.2.2.2,
    final.2.2.1, final.2.2.2.1.trans entry.live, ?_, ?_, ?_⟩
  · rw [List.length_append]
    change 15 + guardTrace.length ≤ 22
    omega
  · rw [final.2.1]
    apply BitVec.eq_of_toNat_eq
    have fits : (sealed packet.bytes header).size < 2^64 := by have := decoded.sealed_size.2; omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits, sealedSize]
  · rw [path, guardPC]
    split <;> bv_omega
  · rw [preludeTrace, setup_trace s aligned frameAligned writable rdHeader rdPacket, exactGuard]

end Discv5.MessageDecrypt.ARM64
