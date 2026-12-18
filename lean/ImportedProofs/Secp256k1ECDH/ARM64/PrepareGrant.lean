import ImportedProofs.Secp256k1ECDH.ARM64.Prepare

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (stackRegion_aligned)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.P256.ModPow.ARM64 (mask_aligned)
open Crypto.P256.ModAdd.ARM64 (WriteBlock)
open Secp256k1PublicKey (validScalar)

theorem Entry.scalarStores {s t : State} {events : List InstructionObservation} (h : Entry s)
    (state : Validated s t) (path : LinkedExecution (images s.pc) s events t) :
    t.spAligned = true ∧ WriteBlock t.mem t.sp := by
  have ready := stackRegion_aligned s.sp 384 h.stackAligned (by decide) (by have := h.stackSize; omega)
  have addr : (stack s).base + BitVec.ofNat 64 928 = t.sp := by
    rw [state.sp]
    change s.sp - 1312#64 + 928#64 = _
    bv_omega
  have writes p (hit : (stack s).Contains p) : t.mem.canWrite p 1 = true := by
    rw [Arm64.Memory.canWrite, allPerm_eq_of_perm path.keeps_permissions]
    exact h.stackGrant.writes p hit
  refine ⟨beq_iff_eq.mpr (mask_aligned _ (by rw [state.sp]; exact ready)), ?_⟩
  rw [← addr]
  exact Secp256k1PointAdd.ARM64.write_block h.stackGrant.toReadable.valid writes 928
    (by change 928 + 32 ≤ 1312; decide)

theorem Entry.prepare {s t : State} {events : List InstructionObservation} (h : Entry s)
    (trace : ValidationTrace s t events) (path : LinkedExecution (images s.pc) s events t)
    (peer : (peerPoint s).isSome = true) (valid : validScalar (scalarWords s).value) :
    LinkedExecution (images s.pc) s (events ++ mulEvents t) (mulEntry t) ∧
      (mulEvents t).length = 7 ∧ MulCall s.pc t (mulEntry t) := by
  obtain ⟨pc, state⟩ := trace.accepted peer valid
  obtain ⟨aligned, grants⟩ := h.scalarStores state path
  obtain ⟨run, facts⟩ := prepare_replay pc state.active (path.keeps_code (h.code .wrapper)) aligned grants
  exact ⟨path.append run, facts⟩

end Discv5.Imported.Secp256k1ECDH.ARM64
