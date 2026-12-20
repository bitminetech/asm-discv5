import ImportedProofs.Secp256k1Sign.RecordAppend

namespace Discv5.RecordBuild
open Discv5.Baseline (Address Region)
open Arm64 (Memory)
open AES128GHASH.RV64 (octets)

set_option maxHeartbeats 1800000
set_option maxRecDepth 28000

def liveAt (state work q : Address) : Prop :=
  (⟨state,2096⟩ : Region).Contains q ∨ (⟨work,233⟩ : Region).Contains q

structure HashSpace (state work : Address) (scratch : Address → Prop) : Prop extends Space state work where
  separate : ∀ q, liveAt state work q → ¬scratch q

structure Hashed (state work : Address) (x : Input) (m t : Memory) : Prop where
  fits : (payload x).length ≤ 233
  kept : StateKept m t state
  prior : Buffer t work (payload x)
  value : octets t (work + 1776) 32 = (digest x).toList

variable {state work : Address} {x : Input} {m t n : Memory} {sk : Vector UInt8 32}
  {scratch : Address → Prop}

theorem Space.off_digest (room : Space state work) {q : Address} (live : liveAt state work q) :
    ¬(⟨work + 1776,32⟩ : Crypto.Baseline.Region).Contains q := by
  have valid := room.workValid
  have off : (work + 1776).toNat = work.toNat + 1776 :=
    offset_nat (i := 1776) (by omega)
  intro hit
  simp only [Crypto.Baseline.Region.Contains,off] at hit
  rcases live with h | h
  · apply room.disjoint q h
    simp only [Region.Contains];omega
  · simp only [Region.Contains] at h;omega

theorem HashSpace.hashed (room : HashSpace state work scratch)
    (fit : (payload x).length ≤ 233) (prior : Buffer m work (payload x))
    (frame : ∀ q, ¬scratch q → ¬(⟨work + 1776,32⟩ : Crypto.Baseline.Region).Contains q →
      t.cells q = m.cells q)
    (value : octets t (work + 1776) 32 = (digest x).toList) :
    Hashed state work x m t := by
  have keep (q : Address) (live : liveAt state work q) :=
    frame q (room.separate q live) (room.toSpace.off_digest live)
  refine ⟨fit,fun i h => keep _ (.inl (offset_in room.stateValid h)),prior.keep ?_,value⟩
  intro i hi
  have valid := room.workValid
  exact Crypto.ARM64.Imported.read8_of_cell _ (keep _ (.inr (offset_in (by omega) (by omega))))

theorem Hashed.ready (h : Hashed state work x m t)
    (data : StateInput n state x sk) (before : StateKept n m state) :
    Ready x sk t state (work + 1776) :=
  ⟨h.fits,(data.keep (before.trans h.kept)).secret,h.value⟩

theorem Hashed.before (h : Hashed state work x m t) (before : StateKept n m state) :
    Hashed state work x n t :=
  ⟨h.fits,before.trans h.kept,h.prior,h.value⟩

end Discv5.RecordBuild
