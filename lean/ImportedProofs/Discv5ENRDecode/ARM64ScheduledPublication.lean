import ImportedProofs.Discv5ENRDecode.ARM64LoanSchedule
import ImportedProofs.Discv5ENRDecode.ARM64DecodeExecution

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (BorrowScope Region)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Discv5.Hash.ARM64 (ScheduledPath)
open Discv5.SessionPut.ARM64 (read_bytes_range)

set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

theorem ScalarTrace.image {prog s trace out} (run : ScalarTrace prog s trace out)
    (loaded : ScalarImage prog s.mem) : ScalarImage prog out.mem := by
  induction run with
  | done => exact loaded
  | next ok _ _ tail ih => exact ih (loaded.stable ok tail.live)

theorem ScalarTrace.rules {prog s trace out} (run : ScalarTrace prog s trace out)
    {scope : BorrowScope} (rules : ScopedPermissions scope s.mem) : ScopedPermissions scope out.mem := by
  induction run with
  | done => exact rules
  | next ok _ _ _ ih => exact ih (rules.transport (scalarPerm ok _))

theorem ScalarTrace.permissions {prog s trace out} (run : ScalarTrace prog s trace out)
    (p : BitVec 64) : out.mem.perm p = s.mem.perm p := by
  induction run with
  | done => rfl
  | next ok _ _ _ ih => exact ih.trans (scalarPerm ok _ p)

theorem DecodeExecution.outputReady {base target scratch out stack wire initial final}
    (result : DecodeExecution base target scratch out stack wire initial final)
    (loaded : ScalarImage (Image.program base target) initial.mem)
    {record} (ok : reference scratch.bytes wire = .checked record) :
    ∀ a, out.Contains a → final.mem.canRead a 1 = true := by
  obtain ⟨mid, before, after, ready⟩ := result.initialized record ok
  have live : mid.status = .Running := by
    cases after with
    | refl => exact result.returned.running
    | step step _ => cases step <;> assumption
  obtain ⟨_, prefixRun⟩ := traceOfSteps before live loaded
  obtain ⟨_, suffixRun⟩ := traceOfSteps after result.returned.running (prefixRun.image loaded)
  intro a inside
  have access := ready a inside
  simp only [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree, Bool.and_true, Bool.and_eq_true,
    Bool.not_eq_true'] at access ⊢
  exact ⟨by rw [suffixRun.permissions]; exact access.1, suffixRun.initialized a (.inl access.2)⟩

theorem DecodeExecution.publish {base target scratch out stack wire initial final scope} {actual : State}
    (result : DecodeExecution base target scratch out stack wire initial final)
    (loaded : ScalarImage (Image.program base target) initial.mem)
    (loan : MemoryLoan scope final.mem actual.mem)
    (valid : out.Valid) (size : out.bytes = 3208)
    (held : ∀ a, out.Contains a → scope.protected a) :
    checkedPublication out actual (reference scratch.bytes wire) ∧
    (∀ record, reference scratch.bytes wire = .checked record →
      ∀ a, out.Contains a → actual.mem.canRead a 1 = true) := by
  have ready {record} (ok : reference scratch.bytes wire = .checked record)
      (a : BitVec 64) (inside : out.Contains a) :
      actual.mem.canRead a 1 = true ∧ final.mem.read8 a = actual.mem.read8 a := by
    have access := result.outputReady loaded ok a inside
    simp only [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree, Bool.and_true, Bool.and_eq_true,
      Bool.not_eq_true'] at access ⊢
    obtain ⟨eager, same⟩ := loan.initialized a (held a inside) access.2
    exact ⟨⟨loan.readable a (held a inside) access.1, eager⟩, same⟩
  refine ⟨?_, fun _ ok a h => (ready ok a h).1⟩
  have value := result.value
  cases ok : reference scratch.bytes wire with
  | bufferTooSmall | invalidRecord => trivial
  | checked record =>
    rw [ok] at value
    obtain ⟨bytes, published, content⟩ := value
    refine ⟨bytes, published, Eq.trans ?_ content⟩
    rw [read_bytes_range, read_bytes_range]
    apply List.map_congr_left
    intro i hi
    exact (ready ok _ (caller_region_contains_offset _ valid i (by rw [size]; exact List.mem_range.mp hi))).2.symm

end Discv5.ENRDecode.ARM64
