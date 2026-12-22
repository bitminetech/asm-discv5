import ImportedProofs.Discv5ENRDecode.ARM64Fetch
import ImportedProofs.Discv5ENRDecode.ARM64ExpandRun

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

open Expand (SerialResult)
open Crypto.Secp256k1.Decompress.ARM64 (imagesAt stepBound)

theorem cryptoBeforeReturn {Routine : Type} {images : Routine → Program}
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
    (entry : Expand.Loan s) :
    ∃ events out, Steps (program base target) s out ∧
      LinkedExecution (imagesAt (target .decompress)) s events out ∧
      events.length ≤ stepBound ∧ SerialResult s out ∧
      (∀ event ∈ events, event.pc ≠ s.readReg64 .lr) ∧
      (out.readReg64 .x0 = 0 → ∀ i < 64, out.mem.isLazyFree (s.readReg64 .x1 + BitVec.ofNat 64 i) = false) := by
  obtain ⟨out, events, linked, result, bound, published⟩ := Expand.execute entry
  exact ⟨events, out, replayCrypto linked base target, atCall ▸ linked, bound, result,
    cryptoBeforeReturn linked entry.code.continuation, published⟩

end Discv5.ENRDecode.ARM64
