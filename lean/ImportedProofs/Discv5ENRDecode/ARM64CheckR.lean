import ImportedProofs.Discv5ENRDecode.ARM64CheckTrail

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

def Completed (mark : BitVec 64 → Bool) (known : BitVec 64 → Prop) (b : BitVec 64)
    (d : Verify.Request) (q : PointMul.Point) (s : State) : Prop :=
  ∃ t es, Computation b s d q es t ∧ ReplayReady mark known (es.map observationAccesses)

theorem Trail.reject {slots n k} (h : Trail mark known b d s slots t es n)
    (p : Scan b d q k 760 t) (small : n ≤ 401)
    (no : ¬ ((0 < d.r ∧ d.r < Sign.order) ∧ 0 < d.z ∧ d.z ≤ Sign.order / 2)) :
    Completed mark known b d q s :=
  ⟨_,_,.rejected (h.walk.bound small) (h.walk.reject p no),h.ready⟩

theorem scan_r (h : BeforeScan b d q s) (a : SourceData mark known b d s) :
    Completed mark known b d q s ∨
    ∃ t es, Trail mark known b d s [544] t es 22 ∧ Scan b d q 1 156 t ∧
      t.readReg64 .x15 = d.sig + 32#64 ∧ 0 < d.r ∧ d.r < Sign.order := by
  obtain ⟨w₀,p₀⟩ := h.start
  have k₀ : Trail mark known b d s [] _ _ 1 :=
    ⟨w₀,no_reads _ (by decide +kernel),a.keep w₀,by simp⟩
  obtain ⟨w₁,p₁,e₁⟩ := p₀.readR
  have k₁ := k₀.keep w₁ (input _ _ (by
    change availableSpan _ _ (State.readReg64 _ .x21) 32
    rw [p₀.signature]
    have part := take_span k₀.data.signature 0 32 (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at part
    exact part))
  obtain ⟨w₂,p₂,e₂⟩ := p₁.test_zeroR e₁
  have k₂ := k₁.keep w₂ (no_reads _ (by decide +kernel))
  by_cases zero : d.r = 0
  · rw [if_pos zero] at p₂
    exact .inl (k₂.reject p₂ (by decide) (by omega))
  rw [if_neg zero] at p₂
  obtain ⟨w₃,p₃,e₃⟩ := p₂.test_boundR e₂
  have k₃ := k₂.keep w₃ (bound_r _ (k₂.data.pool p₂))
  by_cases ok : d.r < Sign.order
  · rw [if_pos ok] at p₃
    obtain ⟨w₄,p₄⟩ := p₃.saveR e₃
    have k₄ := k₃.push 544 w₄ (no_reads _ (by decide +kernel)) (store _ 544)
    obtain ⟨w₅,p₅,ptr⟩ := p₄.do_advanceSig
    exact .inr ⟨_,_,k₄.keep w₅ (no_reads _ (by decide +kernel)),p₅,ptr,by omega,ok⟩
  · rw [if_neg ok] at p₃
    exact .inl (k₃.reject p₃ (by decide) (by omega))

end Discv5.ENRDecode.ARM64.Check
