import ImportedProofs.Secp256k1Sign.InitBadTrackRISCV64

namespace Discv5.Init.RISCV64.Example

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.UserRAM
open Discv5.Reseed.RISCV64 (VirtualState PeerPlatform)
open Crypto.Secp256k1.PublicKey.RISCV64 (Image imagesAt codeRegion)
open RecordBuild.Change (window)

set_option maxRecDepth 58000
set_option maxHeartbeats 5200000

open Discv5.Reseed.RISCV64 (SamePermission projected_permissions projectedMemory)
variable {s t : CPU} {m n : RegisterMachine} {e : Edge} {r : Block} {xs : History} {ys : Callees}

theorem local_cases (h : Track s) (loc : Located plan cpu config s r) (localOnly : r.edge = none) :
    r = .args .stage ∨ r = .args .publicKey ∨ r = .checkKey ∨ r = .rejectKey ∨ r = .exit := by
  by_cases skip : r = .rejectKey
  · exact .inr (.inr (.inr (.inl skip)))
  have pc := h.pc
  rw [loc.pc skip] at pc
  unfold ReadyPC at pc
  revert pc localOnly
  cases r with
  | args e | call e => cases e <;> decide +kernel
  | _ => decide +kernel

theorem Track.data (h : Track s) (loc : Located plan cpu config s r) : AccessAt args s r := by
  by_cases localOnly : r.edge = none
  · rcases local_cases h loc localOnly with rfl|rfl|rfl|rfl|rfl
    · change s = cpu ∧ _ at loc
      rw [loc.1]
      exact stage_data
    · change ∀ a ∈ ([] : List Access), a.permitted s.mem = true
      simp
    · change ∀ a ∈ ([] : List Access), a.permitted s.mem = true
      simp
    · change ∀ a ∈ ([] : List Access), a.permitted s.mem = true
      simp
    · rw [Located] at loc
      exact exit_data h.slots loc.1.stack
  · cases r with
    | call e =>
      change ∀ a ∈ ([] : List Access), a.permitted s.mem = true
      simp
    | _ => exact False.elim (localOnly rfl)

theorem Track.step (h : Track s) (loc : Located plan cpu config s r) (localOnly : r.edge = none) :
    Track (runBlock s config r) := by
  rcases local_cases h loc localOnly with rfl|rfl|rfl|rfl|rfl
  · change s = cpu ∧ _ at loc
    rw [loc.1]
    exact track_open
  · exact h.key_args loc
  · rw [Located] at loc
    have outcome : KeyCall.Outcome config args s := by
      rw [KeyCall.Outcome,invalid]
      have status := loc.2
      rw [keyStatus,invalid] at status
      exact status
    obtain ⟨close,mem⟩ := key_invalid loc.1 outcome invalid
    exact h.tail mem (.inl close.pc)
  · exact h
  · rw [Located] at loc
    exact h.tail loc.2.memory (.inr loc.2.abi.continuation)

end Discv5.Init.RISCV64.Example
