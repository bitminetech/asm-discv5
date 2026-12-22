import ImportedProofs.Discv5ENRDecode.ARM64CheckS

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

theorem setup (k₀ : Trail mark known b d s [608,576,544] t es 401)
    (p₀ : Setup b d q 0 316 t) :
    ∃ u ev, Trail mark known b d s [160,128,96,800,768,608,576,544] u ev 449 ∧
      Setup b d q 5 440 u := by
  obtain ⟨w₁,p₁⟩ := p₀.oneSlot
  have k₁ := k₀.push 768 w₁ (no_reads _ (by decide +kernel)) (one _)
  obtain ⟨w₂,p₂⟩ := p₁.squareSlot
  obtain ⟨r₂,a₂⟩ := literal .square _ (by
    rw [p₁.address_square]
    exact take_span k₁.data.table 176 32 (by decide))
  have k₂ := k₁.push 800 w₂ r₂ a₂
  obtain ⟨w₃,p₃⟩ := p₂.xSlot
  obtain ⟨r₃,a₃⟩ := literal .x _ (by
    rw [p₂.address_x]
    exact take_span k₂.data.table 208 32 (by decide))
  have k₃ := k₂.push 96 w₃ r₃ a₃
  obtain ⟨w₄,p₄⟩ := p₃.ySlot
  obtain ⟨r₄,a₄⟩ := literal .y _ (by
    rw [p₃.address_y]
    exact take_span k₃.data.table 240 32 (by decide))
  have k₄ := k₃.push 128 w₄ r₄ a₄
  obtain ⟨w₅,p₅⟩ := p₄.zSlot
  obtain ⟨r₅,a₅⟩ := literal .z _ (by
    rw [p₄.address_z]
    exact take_span k₄.data.table 40 32 (by decide))
  have k₅ := k₄.push 160 w₅ r₅ a₅
  exact ⟨_,_,k₅.bound (by decide),p₅⟩

theorem prepared (h : Trail mark known b d s [160,128,96,800,768,608,576,544] t es 449)
    (p : Setup b d q 5 440 t) : PreparedData mark (after known es) b t := by
  refine ⟨?_,h.data.table,h.data.key,?_,p.pool⟩
  · intro j hj
    simp only [inputs,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl
    · exact h.written 544 (by decide)
    · exact h.written 576 (by decide)
    · exact h.written 608 (by decide)
    · exact h.written 768 (by decide)
    · exact h.written 800 (by decide)
  · exact availableSpan_join (availableSpan_join (h.written 96 (by decide))
      (right := 32) (by rw [BitVec.add_assoc]; exact h.written 128 (by decide)))
      (right := 32) (by rw [BitVec.add_assoc]; exact h.written 160 (by decide))

theorem compute (z : Site b v) (h : BeforeScan b d q s) (a : SourceData mark known b d s) :
    Completed mark known b d q s := by
  rcases scan_r h a with done | ⟨_,_,k₁,p₁,ptr,r⟩
  · exact done
  rcases scan_s k₁ p₁ ptr with done | ⟨_,_,k₂,p₂,l⟩
  · exact done
  obtain ⟨_,_,k₃,p₃⟩ := scan_e k₂ p₂
  obtain ⟨_,_,k₄,p₄⟩ := setup k₃ p₃
  have ok := p₄.accept ⟨r,l⟩
  obtain ⟨_,_,_,body,_⟩ := ok.paired ok rfl rfl
  refine ⟨_,_,.full k₄.walk body,?_⟩
  rw [List.map_append,replayReady_append]
  exact ⟨k₄.ready,arithmetic z body (prepared k₄ p₄)⟩

end Discv5.ENRDecode.ARM64.Check
