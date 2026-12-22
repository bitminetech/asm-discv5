import ImportedProofs.Discv5ENRDecode.ARM64CheckResult

namespace Discv5.ENRDecode.ARM64

open Arm64
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (InstructionObservation)
open Discv5.IDVerify.Supplier.ARM64 (images)
open Crypto.Secp256k1.Verify.ARM64 (expected stepBound)
open Discv5.Imported.Secp256k1Verify (reference)
open Check (Returned entryInput Loan staged paint)

set_option maxRecDepth 22000
set_option maxHeartbeats 3200000

/-- For a checked replay on original memory, every byte of a published verdict
is initialized by the observed store, so the following ENR load needs only its
raw read permission. -/
theorem replayedVerdict_read {Routine : Type} {before final : State} {imageAt : Routine → Program}
    {events : List InstructionObservation} (path : LinkedExecution imageAt before events final)
    (paint : BitVec 64 → Bool) (s : State) (known : BitVec 64 → Prop)
    (initial : before = s.setMem (eagerOn paint s.mem))
    (clean : ∀ a, known a → s.mem.isLazyFree a = false)
    (ready : ReplayReady paint known (events.map observationAccesses))
    (rawRead : s.mem.allPerm (fun p => p.r) (s.readReg64 .x3) 8 = true)
    (published : final.readReg64 .x0 = 0 → ∀ i < 8, ∃ event ∈ events,
      before.readReg64 .x3 + BitVec.ofNat 64 i ∈ (observationAccesses event).writes) :
    ∃ out, LinkedExecution imageAt s events out ∧ final = out.setMem (eagerOn paint out.mem) ∧
      (out.readReg64 .x0 = 0 → out.mem.canRead (s.readReg64 .x3) 8 = true) := by
  obtain ⟨out, path, finalEq, eager⟩ := replayCryptoPath path paint s known initial clean ready
  refine ⟨out, path, finalEq, fun ok => ?_⟩
  have ghostOK : final.readReg64 .x0 = 0 := by rw [finalEq]; exact ok
  have writes : ∀ i < 8, replayWritten known (events.map observationAccesses)
      (s.readReg64 .x3 + BitVec.ofNat 64 i) := by
    intro i fits
    obtain ⟨event, present, wrote⟩ := published ghostOK i fits
    apply replayWritten_iff.mpr
    refine .inr ⟨observationAccesses event, List.mem_map_of_mem present, ?_⟩
    rw [initial] at wrote
    exact wrote
  have perms : out.mem.allPerm (fun p => p.r) (s.readReg64 .x3) 8 = true := by
    have same (address : BitVec 64) (count : Nat) :
        out.mem.allPerm (fun p => p.r) address count =
          s.mem.allPerm (fun p => p.r) address count := by
      induction count generalizing address with
      | zero => rfl
      | succ n ih =>
          simp only [Memory.allPerm, path.keeps_permissions, ih]
    rw [same]
    exact rawRead
  simp only [Memory.canRead, Bool.and_eq_true]
  exact ⟨perms, (allEager_iff _ _ _).mpr fun i fits => eager _ (writes i fits)⟩

attribute [local irreducible] expected reference entryInput

theorem replayVerifier {s : State} (loan : Loan s)
    (rawRead : s.mem.allPerm (fun p => p.r) (s.readReg64 .x3) 8 = true) :
    ∃ events out, LinkedExecution (images s.pc) s events out ∧ events.length ≤ stepBound ∧
      Returned s out (reference (entryInput s)) ∧
      (out.readReg64 .x0 = 0 → out.mem.canRead (s.readReg64 .x3) 8 = true) := by
  obtain ⟨shadow,events,path,ready,published⟩ := Check.execute loan.site loan.code_staged.table loan.data
  have result := Check.returned loan.site path
  have bound := path.bounded.2
  have writes (ok : shadow.readReg64 .x0 = 0) : Check.Publishes (staged s) events := by
    apply published
    intro bad
    obtain ⟨_,r,_⟩ := path.result
    rw [r.status,bad] at ok
    exact (by decide : (5#64 : BitVec 64) ≠ 0) ok
  obtain ⟨out,run,same,read⟩ := replayedVerdict_read (Check.linked_path path) (paint s) s
    (fun _ => False) rfl (fun _ h => h.elim) ready rawRead writes
  rw [same,Check.entry_staged] at result
  exact ⟨events,out,run,bound,result.transfer,read⟩

end Discv5.ENRDecode.ARM64
