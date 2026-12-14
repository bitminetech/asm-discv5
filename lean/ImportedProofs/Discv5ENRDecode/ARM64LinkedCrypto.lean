import ImportedProofs.Discv5ENRDecode.ARM64Fetch
import ImportedProofs.Discv5ENRDecode.ARM64DecompressReplay
import ImportedProofs.Discv5ENRDecode.ARM64VerifyPublication

namespace Discv5.ENRDecode.ARM64
open Arm64 Image
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 8192

private theorem evalNoSyscalls : evalSvc noSyscalls = noSyscalls := by
  funext s
  cases s
  simp [evalSvc, noSyscalls, State.setStatus]

/-- Every supplier retirement fetches from the same physical memory as the
ENR caller. The caller's program has no external dispatch hooks and uses
the supplier's no-syscall evaluator. -/
theorem replayCrypto {Routine : Type} {images : Routine → Program} {s out : State}
    {events : List InstructionObservation} (run : LinkedExecution images s events out)
    (base : BitVec 64) (target : Callee → BitVec 64) :
    Steps (program base target) s out := by
  induction run with
  | nil => exact .refl _
  | @step before _ op r _ _ live _ fetched _ ih =>
    have fetch : (program base target).fetchMem before.mem before.pc = some op := by
      unfold Program.fetchMem at fetched ⊢
      rw [noHooks]
      split at fetched
      · contradiction
      · exact fetched
    have eq : (program base target).evalInst op before = Crypto.ChaCha20.ARM64.execute op before := by
      change execInstWithSvc (evalSvc noSyscalls) op before = execInstWithSvc noSyscalls op before
      rw [evalNoSyscalls]
    exact .step (.exec live fetch) (eq.symm ▸ ih)

open Discv5.Imported.Secp256k1Decompress.ARM64 (Entry SerialResult hasSerialTrace)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

private theorem cryptoBeforeReturn {Routine : Type} {images : Routine → Program}
    {s out : State} {events : List InstructionObservation} {link : BitVec 64}
    (run : LinkedExecution images s events out) (outside : ∀ r, (images r).fetch link = none) :
    ∀ event ∈ events, event.pc ≠ link := by
  induction run with
  | nil => simp
  | @step before _ _ r _ _ _ site _ _ ih =>
    intro event member
    rcases List.mem_cons.mp member with first | later
    · subst event
      intro atReturn
      change before.pc = link at atReturn
      rw [atReturn, outside r] at site
      contradiction
    · exact ih event later

/-- Link the original-memory decompressor replay at the ENR call. The returned
point initialization follows from the four observed pair stores. -/
theorem runLinkedDecompress {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (atCall : s.pc = target .decompress)
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (clean : ∀ a, known a → s.mem.isLazyFree a = false)
    (unpainted : ∀ a, ¬ (Discv5.Imported.Secp256k1Decompress.ARM64.stack s).Contains a →
      ¬ (Discv5.Imported.Secp256k1Decompress.ARM64.output s).Contains a → paint a = false)
    (entry : Entry (s.setMem (eagerOn paint s.mem)))
    (inverseExponent : (readLimbs s.mem (s.pc + 0x1b48#64)).value =
      Discv5.Imported.Secp256k1PointAffine.inverseExponent)
    (temporal : ∀ {events final},
      LinkedExecution (Discv5.Imported.Secp256k1Decompress.ARM64.images s.pc)
        (s.setMem (eagerOn paint s.mem)) events final →
      hasSerialTrace (s.setMem (eagerOn paint s.mem)) final events →
      ReplayReady paint known (events.map observationAccesses))
    (continuation : ∀ r,
      (Discv5.Imported.Secp256k1Decompress.ARM64.images s.pc r).fetch (s.readReg64 .lr) = none) :
    ∃ events out, Steps (program base target) s out ∧
      LinkedExecution (Discv5.Imported.Secp256k1Decompress.ARM64.images (target .decompress)) s events out ∧
      events.length ≤ 236715 ∧ SerialResult s out ∧
      (∀ event ∈ events, event.pc ≠ s.readReg64 .lr) ∧
      (out.readReg64 .x0 = 0 → ∀ i < 64, out.mem.isLazyFree (s.readReg64 .x1 + BitVec.ofNat 64 i) = false) := by
  obtain ⟨events, out, linked, bound, result, published⟩ :=
    replayDecompressor paint known clean unpainted entry inverseExponent temporal
  exact ⟨events, out, replayCrypto linked base target, atCall ▸ linked, bound, result,
    cryptoBeforeReturn linked continuation, published⟩

open Discv5.Imported.Secp256k1Verify.ARM64 (CurveConstants Returned entryInput instructionBound)

/-- Link the verifier replay to the actual ENR binary using the original state.
The verdict load is granted by the verifier's observed publication. -/
theorem runLinkedVerifyReplay {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (atCall : s.pc = target .verify)
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (clean : ∀ a, known a → s.mem.isLazyFree a = false)
    (unpainted : ∀ a, ¬ (Discv5.Imported.Secp256k1Verify.ARM64.stack s).Contains a →
      ¬ (Discv5.Imported.Secp256k1Verify.ARM64.output s).Contains a → paint a = false)
    (rawRead : s.mem.allPerm (fun p => p.r) (s.readReg64 .x3) 8 = true)
    (entry : Discv5.Imported.Secp256k1Verify.ARM64.Entry (s.setMem (eagerOn paint s.mem)))
    (curve : CurveConstants (s.setMem (eagerOn paint s.mem)))
    (ops : VerifySignatureOperands (s.setMem (eagerOn paint s.mem)) paint known)
    (digest : availableSpan paint known (s.readReg64 .x1) 32)
    (continuation : ∀ r,
      (Discv5.Imported.Secp256k1Verify.ARM64.images s.pc r).fetch (s.readReg64 .lr) = none) :
    ∃ events out, Steps (program base target) s out ∧
      LinkedExecution (Discv5.Imported.Secp256k1Verify.ARM64.images (target .verify)) s events out ∧
      events.length ≤ instructionBound ∧
      Returned s out (Discv5.Imported.Secp256k1Verify.reference (entryInput s)) ∧
      (∀ event ∈ events, event.pc ≠ s.readReg64 .lr) ∧
      (out.readReg64 .x0 = 0 → out.mem.canRead (s.readReg64 .x3) 8 = true) := by
  obtain ⟨events, out, linked, bound, result, read⟩ :=
    replayVerifier paint known clean unpainted rawRead entry curve ops digest
  exact ⟨events, out, replayCrypto linked base target, atCall ▸ linked, bound, result,
    cryptoBeforeReturn linked continuation, read⟩


end Discv5.ENRDecode.ARM64
