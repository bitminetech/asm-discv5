import ImportedProofs.Secp256k1Verify.RISCV64.ScalarPrefix

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (Op observations)
open Discv5.Imported.Secp256k1LiftX.RISCV64 (nativeFieldCode)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.ModPow (encodeMont)
open Crypto.P256.ModPow.RISCV64 (read_limbs_of_agreement)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_subset regionSlices_disjoint)

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

attribute [local irreducible] localWord Crypto.P256.ModMul.referenceValue Crypto.P256.ModPow.referenceValue encodeMont
  scalarCost inverseCost Site.calledState Site.mulAfter Site.mulTrace

private theorem product_lt (a b : Nat) : Crypto.P256.ModMul.referenceValue order a b < order := by
  unfold Crypto.P256.ModMul.referenceValue
  have positive : 0 < (order : Int) := by exact_mod_cast order_positive
  exact (Int.toNat_lt (Int.emod_nonneg _ positive.ne')).mpr (Int.emod_lt_of_pos _ positive)

def TripleProductTrace (s u : CPU) (a b c : Site) (events : List (List Access)) : Prop :=
  ∃ v w first middle last, ProductTrace s u a first ∧ ProductTrace s v b middle ∧
    ProductTrace s w c last ∧ events = (first ++ middle) ++ last

private theorem CallableEntry.hashQuotient {s u : CPU} {history : List (List Access)}
    (h : CallableEntry s) (curve : CurveConstants s)
    (past : Replay (images s.pc) s history u) (state : ScalarState s u)
    (pc : u.pc = s.pc + BitVec.ofNat 64 Site.encodeHash.argumentOffset)
    {r sig hash : Nat} (input : ScalarInputs s u r sig hash)
    (inv : localWord s u 640 = Crypto.P256.ModPow.referenceValue order (encodeMont order sig) (order - 2))
    (sigPos : 0 < sig) (sigBound : sig < order)  :
    ∃ t events, Replay (images s.pc) u events t ∧
      t.pc = s.pc + BitVec.ofNat 64 Site.encodeR.argumentOffset ∧ ScalarState s t ∧
      ScalarInputs s t r sig hash ∧ localWord s t 640 = localWord s u 640 ∧
      localWord s t 672 = (((hash : ZMod order) * Discv5.Imported.Secp256k1Verify.inverse sig).val) ∧
      (∀ p, ¬ (inverseWork s).Contains p → ¬ (pointSlot s 640 128).Contains p → t.mem.cells p = u.mem.cells p) ∧ events.length ≤ 3 * scalarCost ∧
      TripleProductTrace s u .encodeHash .scaleHash .decodeU1 events := by
  have left : localWord s u Site.encodeHash.operand < order := by
    change localWord s u 608 < order
    rw [input.hash]
    exact Nat.mod_lt _ order_positive
  have r2 : localWord s u Site.encodeHash.other < order := by
    change localWord s u 800 < order
    rw [input.radix]
    decide
  have inverseBound : localWord s u 640 < order := by
    rw [inv, child_power sig sigBound]
    exact encode_lt _
  obtain ⟨v, first, runV, encoded, nV, observedV⟩ := h.scalarProduct curve past state .encodeHash rfl pc left r2
  have inverseV := encoded.keeps h.geometry 640 (by decide) (by decide)
  have valV : localWord s v 736 = encodeMont order (hash % order) := by
    have value : localWord s v 736 = Crypto.P256.ModMul.referenceValue order
      (localWord s u 608) (localWord s u 800) := encoded.value
    rw [value, input.hash, input.radix, encode_mul_each _ (Nat.mod_lt _ order_positive)]
  have vLive : localWord s v 736 < order := by rw [valV]; exact encode_lt _
  have rightInv : localWord s v Site.scaleHash.other < order := by
    change localWord s v 640 < order
    rw [inverseV]
    exact inverseBound
  obtain ⟨w, middle, runW, scaled, nW, observedW⟩ :=
    h.scalarProduct curve (past.append runV) encoded.state .scaleHash rfl encoded.pc vLive rightInv
  have valW : localWord s w 672 = Crypto.P256.ModMul.referenceValue order
      (encodeMont order (hash % order)) (localWord s u 640) := by
    have value : localWord s w 672 = Crypto.P256.ModMul.referenceValue order
      (localWord s v 736) (localWord s v 640) := scaled.value
    rw [value, valV, inverseV]
  have wLive : localWord s w 672 < order := by
    rw [valW]
    exact product_lt _ _
  have one : localWord s w Site.decodeU1.other = 1 := by
    change localWord s w 768 = 1
    rw [scaled.keeps h.geometry 768 (by decide) (by decide), encoded.keeps h.geometry 768 (by decide) (by decide), input.one]
  have oneFit : localWord s w Site.decodeU1.other < order := by rw [one]; decide
  obtain ⟨t, last, finish, decoded, nT, observedT⟩ :=
    h.scalarProduct curve ((past.append runV).append runW) scaled.state .decodeU1 rfl scaled.pc wLive oneFit
  have keep (off : Nat) (fit : off + 32 ≤ 944) (away : off + 32 ≤ 672 ∨ 704 ≤ off)
      (scratch : off + 32 ≤ 736 ∨ 768 ≤ off) : localWord s t off = localWord s u off :=
    (decoded.keeps h.geometry off fit away).trans ((scaled.keeps h.geometry off fit away).trans (encoded.keeps h.geometry off fit scratch))
  refine ⟨t, (first ++ middle) ++ last, (runV.append runW).append finish, decoded.pc, decoded.state,
    input.transport ?_, keep 640 (by decide) (by decide) (by decide), ?_, ?_, ?_,
    ⟨v, w, first, middle, last, observedV, observedW, observedT, rfl⟩⟩
  · intro off member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl <;> exact keep _ (by decide) (by decide) (by decide)
  · have value : localWord s t 672 = Crypto.P256.ModMul.referenceValue order
        (localWord s w 672) (localWord s w 768) := decoded.value
    change localWord s w 768 = 1 at one
    rw [value, valW, one, inv]
    exact child_quotient hash sig sigPos sigBound
  · intro p work dest
    exact (decoded.scalar_frame h.geometry (by decide) p work dest).trans
      ((scaled.scalar_frame h.geometry (by decide) p work dest).trans (encoded.scalar_frame h.geometry (by decide) p work dest))
  · simp only [List.length_append, nV, nW, nT]
    omega

private theorem CallableEntry.rQuotient {s u : CPU} {history : List (List Access)}
    (h : CallableEntry s) (curve : CurveConstants s)
    (past : Replay (images s.pc) s history u) (state : ScalarState s u)
    (pc : u.pc = s.pc + BitVec.ofNat 64 Site.encodeR.argumentOffset)
    {r sig hash : Nat} (input : ScalarInputs s u r sig hash)
    (inv : localWord s u 640 = Crypto.P256.ModPow.referenceValue order (encodeMont order sig) (order - 2))
    (sigPos : 0 < sig) (sigBound : sig < order) (rBound : r < order) :
    ∃ t events, Replay (images s.pc) u events t ∧
      t.pc = s.pc + BitVec.ofNat 64 Site.generatorProduct.argumentOffset ∧ ScalarState s t ∧
      ScalarInputs s t r sig hash ∧ localWord s t 640 = localWord s u 640 ∧
      localWord s t 672 = localWord s u 672 ∧
      localWord s t 704 = (((r : ZMod order) * Discv5.Imported.Secp256k1Verify.inverse sig).val) ∧
      (∀ p, ¬ (inverseWork s).Contains p → ¬ (pointSlot s 640 128).Contains p → t.mem.cells p = u.mem.cells p) ∧ events.length ≤ 3 * scalarCost ∧
      TripleProductTrace s u .encodeR .scaleR .decodeU2 events := by
  have left : localWord s u Site.encodeR.operand < order := by
    change localWord s u 544 < order
    rw [input.r]
    exact rBound
  have r2 : localWord s u Site.encodeR.other < order := by
    change localWord s u 800 < order
    rw [input.radix]
    decide
  have inverseBound : localWord s u 640 < order := by
    rw [inv, child_power sig sigBound]
    exact encode_lt _
  obtain ⟨v, first, runV, encoded, nV, observedV⟩ := h.scalarProduct curve past state .encodeR rfl pc left r2
  have inverseV := encoded.keeps h.geometry 640 (by decide) (by decide)
  have valV : localWord s v 736 = encodeMont order (r) := by
    have value : localWord s v 736 = Crypto.P256.ModMul.referenceValue order
      (localWord s u 544) (localWord s u 800) := encoded.value
    rw [value, input.r, input.radix, encode_mul_each _ rBound]
  have vLive : localWord s v 736 < order := by rw [valV]; exact encode_lt _
  have rightInv : localWord s v Site.scaleR.other < order := by
    change localWord s v 640 < order
    rw [inverseV]
    exact inverseBound
  obtain ⟨w, middle, runW, scaled, nW, observedW⟩ :=
    h.scalarProduct curve (past.append runV) encoded.state .scaleR rfl encoded.pc vLive rightInv
  have valW : localWord s w 704 = Crypto.P256.ModMul.referenceValue order
      (encodeMont order (r)) (localWord s u 640) := by
    have value : localWord s w 704 = Crypto.P256.ModMul.referenceValue order
      (localWord s v 736) (localWord s v 640) := scaled.value
    rw [value, valV, inverseV]
  have wLive : localWord s w 704 < order := by
    rw [valW]
    exact product_lt _ _
  have one : localWord s w Site.decodeU2.other = 1 := by
    change localWord s w 768 = 1
    rw [scaled.keeps h.geometry 768 (by decide) (by decide), encoded.keeps h.geometry 768 (by decide) (by decide), input.one]
  have oneFit : localWord s w Site.decodeU2.other < order := by rw [one]; decide
  obtain ⟨t, last, finish, decoded, nT, observedT⟩ :=
    h.scalarProduct curve ((past.append runV).append runW) scaled.state .decodeU2 rfl scaled.pc wLive oneFit
  have keep (off : Nat) (fit : off + 32 ≤ 944) (away : off + 32 ≤ 704 ∨ 736 ≤ off)
      (scratch : off + 32 ≤ 736 ∨ 768 ≤ off) : localWord s t off = localWord s u off :=
    (decoded.keeps h.geometry off fit away).trans ((scaled.keeps h.geometry off fit away).trans (encoded.keeps h.geometry off fit scratch))
  refine ⟨t, (first ++ middle) ++ last, (runV.append runW).append finish, decoded.pc, decoded.state,
    input.transport ?_, keep 640 (by decide) (by decide) (by decide),
    keep 672 (by decide) (by decide) (by decide), ?_, ?_, ?_,
    ⟨v, w, first, middle, last, observedV, observedW, observedT, rfl⟩⟩
  · intro off member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl <;> exact keep _ (by decide) (by decide) (by decide)
  · have value : localWord s t 704 = Crypto.P256.ModMul.referenceValue order
        (localWord s w 704) (localWord s w 768) := decoded.value
    change localWord s w 768 = 1 at one
    rw [value, valW, one, inv]
    simpa only [Nat.mod_eq_of_lt rBound] using child_quotient r sig sigPos sigBound
  · intro p work dest
    exact (decoded.scalar_frame h.geometry (by decide) p work dest).trans
      ((scaled.scalar_frame h.geometry (by decide) p work dest).trans (encoded.scalar_frame h.geometry (by decide) p work dest))
  · simp only [List.length_append, nV, nW, nT]
    omega

structure ComputedScalars (s u t : CPU) (r sig hash : Nat) : Prop where
  pc : t.pc = s.pc + BitVec.ofNat 64 Site.generatorProduct.argumentOffset
  state : ScalarState s t
  signatureR : localWord s t 544 = r
  scalarG : localWord s t 672 = (((hash : ZMod order) * Discv5.Imported.Secp256k1Verify.inverse sig).val)
  scalarQ : localWord s t 704 = (((r : ZMod order) * Discv5.Imported.Secp256k1Verify.inverse sig).val)
  frame : ∀ p, ¬ (inverseWork s).Contains p → ¬ (pointSlot s 640 128).Contains p → t.mem.cells p = u.mem.cells p

def ScalarsTrace (s u : CPU) (events : List (List Access)) : Prop :=
  ∃ v w first second third, InversePrefixTrace s u first ∧
    TripleProductTrace s v .encodeHash .scaleHash .decodeU1 second ∧
    TripleProductTrace s w .encodeR .scaleR .decodeU2 third ∧ events = (first ++ second) ++ third

theorem CallableEntry.computeScalars_observed {s u : CPU} {history : List (List Access)}
    (h : CallableEntry s) (curve : CurveConstants s)
    (past : Replay (images s.pc) s history u) (state : ScalarState s u)
    (pc : u.pc = s.pc + BitVec.ofNat 64 Site.encodeS.argumentOffset)
    {r sig hash : Nat} (input : ScalarInputs s u r sig hash) (rBound : r < order)
    (sigPos : 0 < sig) (sigBound : sig < order) :
    ∃ t events, Replay (images s.pc) u events t ∧ ComputedScalars s u t r sig hash ∧
      events.length ≤ 7 * scalarCost + inverseCost ∧ ScalarsTrace s u events := by
  obtain ⟨v, first, inverseRun, vPC, vState, vInput, inv, vFrame, vCount, observedV⟩ :=
    h.prepareInverse curve past state pc input sigBound
  obtain ⟨w, second, hashRun, wPC, wState, wInput, invSame, vG, wFrame, wCount, observedW⟩ :=
    h.hashQuotient curve (past.append inverseRun) vState vPC vInput inv sigPos sigBound
  obtain ⟨t, third, rRun, tPC, tState, tInput, _, sameG, vQ, tFrame, tCount, observedT⟩ :=
    h.rQuotient curve ((past.append inverseRun).append hashRun) wState wPC wInput
      (invSame.trans inv) sigPos sigBound rBound
  refine ⟨t, (first ++ second) ++ third, (inverseRun.append hashRun).append rRun,
    ⟨tPC, tState, tInput.r, sameG.trans vG, vQ, ?_⟩, ?_,
    ⟨v,w,first,second,third,observedV,observedW,observedT,rfl⟩⟩
  · intro p work dest
    exact (tFrame p work dest).trans ((wFrame p work dest).trans (vFrame p work dest))
  · simp only [List.length_append]
    omega

theorem CallableEntry.computeScalars {s u : CPU} {history : List (List Access)}
    (h : CallableEntry s) (curve : CurveConstants s)
    (past : Replay (images s.pc) s history u) (state : ScalarState s u)
    (pc : u.pc = s.pc + BitVec.ofNat 64 Site.encodeS.argumentOffset)
    {r sig hash : Nat} (input : ScalarInputs s u r sig hash) (rBound : r < order)
    (sigPos : 0 < sig) (sigBound : sig < order) :
    ∃ t events, Replay (images s.pc) u events t ∧ ComputedScalars s u t r sig hash ∧
      events.length ≤ 7 * scalarCost + inverseCost := by
  obtain ⟨t,events,replay,computed,bound,_⟩ :=
    h.computeScalars_observed curve past state pc input rBound sigPos sigBound
  exact ⟨t,events,replay,computed,bound⟩

end Discv5.Imported.Secp256k1Verify.RISCV64
