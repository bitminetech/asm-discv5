import ImportedProofs.Secp256k1Verify.ARM64.SumNormalize
import ImportedProofs.Secp256k1Verify.ARM64.PointDecision
import ImportedProofs.Secp256k1Verify.ARM64.Publish

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (savedRegister read64_eq_of_cells)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Secp256k1LiftX (ProjectivePoint liftX)

set_option maxRecDepth 24000
set_option maxHeartbeats 11000000

def entryInput (s : State) : Input :=
  ⟨inputTag s, inputX s, inputHash s, inputR s, inputS s⟩

def instructionBound : Nat :=
  120060 + 19 + 31 + 117316 + 2 * (4 + Secp256k1PointMul.ARM64.instructionCount) +
    (4 + Secp256k1PointAdd.ARM64.instructionCount) + 116673 + 25 + 10

structure Returned (s t : State) (result : Result) : Prop where
  continuation : t.pc = s.readReg64 .lr
  live : t.status = .Running
  stackRestored : t.sp = s.sp
  status : t.readReg64 .x0 = BitVec.ofNat 64 result.status
  abiSaved : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  resultWord : t.mem.read64 (s.readReg64 .x3) =
    match result with
    | .invalidKey => s.mem.read64 (s.readReg64 .x3)
    | .checked value => if value then 1#64 else 0#64
  frame : ∀ p, ¬ (stack s).Contains p →
    (result = .invalidKey ∨ ¬ (output s).Contains p) → t.mem.cells p = s.mem.cells p

def VerdictTrace (s t out : State) (events : List InstructionObservation) : Prop :=
  ∃ before decideTrace publishTrace, DecisionTrace t before decideTrace ∧
    before.pc = s.pc + 0x2f8#64 ∧ before.sp = s.sp - 928#64 ∧ before.status = .Running ∧
    before.readReg64 .x22 = s.readReg64 .x3 ∧ PublishedTrace before out publishTrace ∧
    events = decideTrace ++ publishTrace

theorem Entry.publishVerdict {s t : State} {events : List InstructionObservation}
    {p : ProjectivePoint} (h : Entry s) (run : LinkedExecution (images s.pc) s events t)
    (normalized : AffineStage s t p) :
    ∃ tail out, LinkedExecution (images s.pc) s (events ++ tail) out ∧ tail.length = 35 ∧
      Returned s out (.checked (expectedCheck s p)) ∧ VerdictTrace s t out tail := by
  obtain ⟨td, d, rd, cd, pcD, spD, liveD, dstD, frameD, verdict, decided⟩ :=
    h.pointDecision run normalized.pc normalized.stack normalized.live normalized.output
      normalized.orderRecord normalized.frame
  obtain ⟨tf, out, rf, cf, pcF, liveF, spF, status, written, saved, cells, published⟩ :=
    h.publishReturn rd pcD spD liveD dstD frameD.saved (fun p hp _ => frameD.external p hp)
  have same : ((readLimbs t.mem (t.sp + 480#64)).value % order =
      (readLimbs t.mem (t.sp + 544#64)).value) ↔ expectedCheck s p = true := by
    rw [← normalized.compare, decide_eq_true_eq]
  refine ⟨td ++ tf, out, ?_, ?_, ⟨pcF, liveF, spF, status, saved, ?_, ?_⟩,
    ⟨d, td, tf, decided, pcD, spD, liveD, dstD, published, rfl⟩⟩
  · rw [← List.append_assoc]
    exact rf
  · rw [List.length_append, cd, cf]
  · rw [written, verdict]
    exact if_congr same rfl rfl
  · intro ptr hs hp
    rcases hp with invalid | outside
    · contradiction
    · exact cells ptr hs outside

def AcceptedRun (s out : State) (p : ProjectivePoint) (events : List InstructionObservation) : Prop :=
  ∃ a b c d e f g : State, ∃ sa sb sc sd se sf sg sh : List InstructionObservation,
    AdmittedScalars s a p ∧ hasAcceptedSignatureTrace s a sa ∧
    HashSaved s b p ∧ PrepareHashTrace a b sb ∧
    Prepared s c p ∧ sc = Crypto.HMACSHA256.ARM64.decodedEvents
      (storeOne ++ copyOrderR2 ++ copyGenerator) b ∧
    c = runDecoded (storeOne ++ copyOrderR2 ++ copyGenerator) b ∧
    ComputedScalars s c d (inputR s) (inputS s) (inputHash s) ∧ ScalarCallsTrace s scalarSites sd ∧
    ProductsReturned s e p ∧ ProductsTrace s.pc d se ∧
    SumStage s f p ∧ SumTrace s.pc e sf ∧
    AffineStage s g p ∧ NormalizeTrace f sg ∧ VerdictTrace s g out sh ∧
    events = sa ++ sb ++ sc ++ sd ++ se ++ sf ++ sg ++ sh

theorem Entry.validSignatureReturn {s : State} {p : ProjectivePoint} (h : Entry s)
    (curve : CurveConstants s) (key : liftX (inputTag s) (inputX s) = some p)
    (valid : signatureAllowed (inputR s) (inputS s) = true) :
    ∃ events out, LinkedExecution (images s.pc) s events out ∧ events.length ≤ instructionBound ∧
      Returned s out (.checked (expectedCheck s p)) ∧ AcceptedRun s out p events := by
  obtain ⟨rPositive, rBound, sPositive, sBound, _⟩ := (signatureAllowed_iff _ _).mp valid
  obtain ⟨ta, a, ra, ca, accepted, acceptedTrace⟩ := h.accept_signature key valid
  obtain ⟨th, b, rb, cb, saved, hashTrace⟩ := h.prepare_hash accepted ra
  obtain ⟨ts, c, rc, cc, prepared, setupTrace, setupEnd⟩ := h.setup rb saved
  obtain ⟨tc, d, rd, cd, computed, scalarTrace⟩ :=
    h.computeScalars rc prepared.state prepared.pc prepared.inputs rBound sPositive sBound
  obtain ⟨tp, e, re, ce, products, productTrace⟩ := h.pointProducts rd prepared computed key curve
  obtain ⟨tj, f, rf, cf, summed, sumTrace⟩ := h.pointSum re products key curve
  obtain ⟨tn, g, rg, cg, normalized, affineTrace⟩ := h.pointNormalize rf summed rPositive curve
  obtain ⟨tr, out, rr, cr, final, verdictTrace⟩ := h.publishVerdict rg normalized
  refine ⟨ta ++ th ++ ts ++ tc ++ tp ++ tj ++ tn ++ tr, out, rr, ?_, final,
    ⟨a, b, c, d, e, f, g, ta, th, ts, tc, tp, tj, tn, tr, accepted, acceptedTrace,
      saved, hashTrace, prepared, setupTrace, setupEnd, computed, scalarTrace,
      products, productTrace, summed, sumTrace, normalized, affineTrace, verdictTrace, rfl⟩⟩
  simp only [List.length_append, instructionBound, cb, cc, ce, cf, cr]
  have a1 := Nat.add_le_add_right ca 19
  have a2 := Nat.add_le_add_right a1 31
  have a3 := Nat.add_le_add a2 cd
  have a4 := Nat.add_le_add_right a3 (2 * (4 + Secp256k1PointMul.ARM64.instructionCount))
  have a5 := Nat.add_le_add_right a4 (4 + Secp256k1PointAdd.ARM64.instructionCount)
  have a6 := Nat.add_le_add a5 cg
  have a7 := Nat.add_le_add_right a6 35
  simpa only [Nat.add_assoc] using a7

theorem Entry.serial {s : State} (h : Entry s) (curve : CurveConstants s) :
    ∃ events out, LinkedExecution (images s.pc) s events out ∧ events.length ≤ instructionBound ∧
      Returned s out (reference (entryInput s)) := by
  cases key : liftX (inputTag s) (inputX s) with
  | none =>
    obtain ⟨events, out, path, _, bound, pc, live, stack, status, saves, cells⟩ := h.reject key
    have result : reference (entryInput s) = .invalidKey := by
      unfold reference entryInput
      rw [show (⟨inputTag s, inputX s, inputHash s, inputR s, inputS s⟩ : Input).tag = inputTag s from rfl,
        show (⟨inputTag s, inputX s, inputHash s, inputR s, inputS s⟩ : Input).x = inputX s from rfl, key]
    rw [result]
    refine ⟨events, out, path, bound.trans (by decide +kernel), ⟨pc, live, stack, status, saves, ?_, fun p hs _ => cells p hs⟩⟩
    apply read64_eq_of_cells
    intro i
    apply cells
    intro onStack
    have inOutput := caller_region_contains_offset (output s) h.outputGrant.toReadable.valid i.val
      (by change i.val < 8; exact i.isLt)
    exact h.stackOutput _ ⟨onStack, inOutput⟩
  | some p =>
    cases valid : signatureAllowed (inputR s) (inputS s) with
    | false =>
      obtain ⟨events, out, path, bound, pc, live, stack, status, observed, saves, cells⟩ :=
        h.reject_signature key valid
      have result : reference (entryInput s) = .checked false := by
        simp only [reference, entryInput, key, valid, Bool.false_eq_true, if_false]
      rw [result]
      refine ⟨events, out, path, bound.trans (by decide +kernel), ⟨pc, live, stack, status, saves, observed, ?_⟩⟩
      intro p hs hp
      rcases hp with invalid | outside
      · contradiction
      · exact cells p hs outside
    | true =>
      have result : reference (entryInput s) = .checked (expectedCheck s p) := by
        simp only [reference, entryInput, key, valid, if_true, expectedCheck, expectedPoint]
      rw [result]
      obtain ⟨events, out, run, bound, returned, _⟩ := h.validSignatureReturn curve key valid
      exact ⟨events, out, run, bound, returned⟩

end Discv5.Imported.Secp256k1Verify.ARM64
