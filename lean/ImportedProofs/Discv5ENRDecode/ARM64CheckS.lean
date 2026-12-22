import ImportedProofs.Discv5ENRDecode.ARM64CheckR

namespace Discv5.ENRDecode.ARM64.Check

open Arm64
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Secp256k1 Crypto.Secp256k1.Verify.ARM64
open Discv5.IDVerify.Supplier.ARM64
open Curve (after take_span)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)

set_option maxRecDepth 24000
set_option maxHeartbeats 4200000

variable {b : BitVec 64} {s t u v : State} {mark : BitVec 64 → Bool}
  {known : BitVec 64 → Prop} {es : List InstructionObservation}

variable {d : Verify.Request} {q : PointMul.Point}

attribute [local irreducible] runDecoded decodedEvents

theorem scan_s (k₀ : Trail mark known b d s [544] t es 22) (p₀ : Scan b d q 1 156 t)
    (ptr : t.readReg64 .x15 = d.sig + 32#64) :
    Completed mark known b d q s ∨
    ∃ u ev, Trail mark known b d s [576,544] u ev 43 ∧ Scan b d q 2 240 u ∧
      0 < d.z ∧ d.z ≤ Sign.order / 2 := by
  obtain ⟨w₁,p₁,e₁⟩ := p₀.readS ptr
  have k₁ := k₀.keep w₁ (input _ .secondHalf (by
    change availableSpan _ _ (t.readReg64 .x15) 32
    rw [ptr]
    exact take_span k₀.data.signature 32 32 (by decide)))
  obtain ⟨w₂,p₂,e₂⟩ := p₁.test_zeroS e₁
  have k₂ := k₁.keep w₂ (no_reads _ (by decide +kernel))
  by_cases zero : d.z = 0
  · rw [if_pos zero] at p₂
    exact .inl (k₂.reject p₂ (by decide) (by omega))
  rw [if_neg zero] at p₂
  obtain ⟨w₃,p₃,e₃⟩ := p₂.test_boundS e₂
  have k₃ := k₂.keep w₃ (bound_s p₂ k₂.data.table)
  by_cases large : Sign.order / 2 < d.z
  · rw [if_pos large] at p₃
    exact .inl (k₃.reject p₃ (by decide) (by omega))
  rw [if_neg large] at p₃
  obtain ⟨w₄,p₄⟩ := p₃.saveS e₃
  exact .inr ⟨_,_,k₃.push 576 w₄ (no_reads _ (by decide +kernel)) (store _ 576),p₄,by omega,by omega⟩

theorem scan_e (k₀ : Trail mark known b d s [576,544] t es 43) (p₀ : Scan b d q 2 240 t) :
    ∃ u ev, Trail mark known b d s [608,576,544] u ev 401 ∧ Setup b d q 0 316 u := by
  obtain ⟨w₁,p₁,e₁⟩ := p₀.readE
  have k₁ := k₀.keep w₁ (input _ .digest (by
    change availableSpan _ _ (t.readReg64 .x20) 32
    rw [p₀.digest]
    exact k₀.data.digest))
  obtain ⟨w₂,p₂,e₂⟩ := p₁.reduceE e₁
  have k₂ := k₁.keep w₂ (load_order _ (k₁.data.pool p₁))
  obtain ⟨w₃,p₃⟩ := p₂.saveE e₂
  have k₃ := k₂.push 608 w₃ (no_reads _ (by decide +kernel)) (store _ 608)
  exact ⟨_,_,k₃.bound (by decide),p₃,by intro j hj; omega,by intro ht; omega⟩

end Discv5.ENRDecode.ARM64.Check
