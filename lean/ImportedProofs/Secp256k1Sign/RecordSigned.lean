import ImportedProofs.Secp256k1Sign.RecordHashed

namespace Discv5.RecordBuild
open Discv5.Baseline (Address)
open Arm64 (Memory)
open Discv5.Imported.Secp256k1Sign.Supplier (Writes remap)

set_option maxHeartbeats 2000000
set_option maxRecDepth 26000

variable {state work rc : Address} {x : Input} {sk : Vector UInt8 32} {m n t : Memory}

theorem Hashed.keep (h : Hashed state work x m n)
    (same : StateKept n t state)
    (stable : ∀ i < 2112, t.cells (work + BitVec.ofNat 64 i) = n.cells (work + BitVec.ofNat 64 i)) :
    Hashed state work x m t := by
  have early := h.fits
  refine ⟨early,h.kept.trans same,h.prior.in_work 0 (by simp) (by omega) stable,?_⟩
  rw [← h.value]
  unfold AES128GHASH.RV64.octets
  apply List.map_congr_left
  intro i hi
  have bound := List.mem_range.mp hi
  have eq := stable (1776+i) (by omega)
  rw [BitVec.ofNat_add,← BitVec.add_assoc] at eq
  exact congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _ eq)

structure SignResult (state work : Address) (x : Input) (sk : Vector UInt8 32)
    (m t : Memory) (rc : Address) : Prop where
  fits : (payload x).length ≤ 233
  kept : StateKept m t state
  prior : Buffer t work (payload x)
  failure : rc ≠ 0 → EndResult m t state rc x sk ∧ (reference x sk).1 ∈ [2,22,23]
  success : rc = 0 → ∃ b, signature x sk = .ok b ∧ b.size = 64 ∧ Buffer t (work + 1712) (unpack b)

theorem Hashed.signed (h : Hashed state work x m n) (room : Space state work)
    (writes : Writes n t (work + 1712) rc (signature x sk))
    (frame : ∀ q, liveAt state work q → t.cells q = n.cells q) :
    SignResult state work x sk m t (remap rc) := by
  have keep : StateKept m t state :=
    h.kept.trans (fun i hi => frame _ (.inl (offset_in room.stateValid hi)))
  refine ⟨h.fits,keep,h.prior.keep ?_,signer_failed h.fits keep writes,signer_output writes⟩
  intro i hi
  have valid := room.workValid
  have bound := h.fits
  exact Crypto.ARM64.Imported.read8_of_cell _ (frame _ (.inr (offset_in (by omega) (by omega))))

end Discv5.RecordBuild
