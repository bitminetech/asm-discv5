import Requirements.Discv5ReseedARM64
import ImportedProofs.Discv5ReseedARM64.FullSchedule
import ImportedProofs.Discv5ReseedARM64.WrapperBounds

namespace Discv5.Reseed.ARM64
open Arm64 Crypto.Baseline Crypto.ARM64.Imported
set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

theorem FetchedTrace.evaluated {p : Program} {s out : State} {trace : List InstructionObservation}
    (run : FetchedTrace p s trace out) : evaluate p trace.length s = some (out, trace) := by
  induction run with
  | done s running => simp [evaluate, running]
  | @step s out op rest allowed running fetched evaluated tail ih =>
    have observed : scheduledObservation p op s = instructionObservation op s := by
      unfold scheduledObservation instructionObservation
      rw [evaluated]
    simp (config := { decide := true }) [evaluate, running, fetched, ih, observed]

theorem combinedTrace_length {base target : Word} {branch : BitVec 32} {s out : State}
    {fpcr : BitVec 32} {trace : List InstructionObservation}
    (valid : SerialReseed base target branch s out fpcr trace) :
    (combinedTrace base target s trace).length = stepsRequired := by
  obtain ⟨other, _, called⟩ := valid.importedTrace
  have size : (message s).bytes.size = 64 := byteList_count (initialKey s) (initialEntropy s)
  have length := serial_observed_length _ _ _ _ called.trace
  rw [size] at length
  simp only [combinedTrace, List.length_append, length, stepsRequired]
  have first : (entryTrace base s.sp (s.readReg64 .x0) (s.readReg64 .x1)).length = 25 := rfl
  have last : (exitTrace (base + 104#64) (privateSP s) (s.readReg64 .x30)).length = 8 := rfl
  rw [first, last]
  simp only [List.length_singleton]
  omega

theorem canonical {base target : Word} {branch : BitVec 32} {s : State}
    (entry : Entry base target branch s) :
    ∃ out trace, SerialReseed base target branch s out 0#32 trace ∧
      Completed base target branch s out (combinedTrace base target s trace) := by
  obtain ⟨out, trace, valid⟩ := serial_reseed entry 0#32
  have evaluated := (reseed_fetched entry valid).evaluated
  rw [combinedTrace_length valid] at evaluated
  exact ⟨out, trace, valid, evaluated⟩

theorem Completed.result {base target : Word} {branch : BitVec 32} {s out : State}
    {trace : List InstructionObservation} (entry : Entry base target branch s)
    (done : Completed base target branch s out trace) :
    ∃ childTrace, SerialReseed base target branch s out 0#32 childTrace ∧
      trace = combinedTrace base target s childTrace := by
  obtain ⟨stateOut, childTrace, valid, run⟩ := canonical entry
  have same := Option.some.inj (done.symm.trans run)
  have eq := Prod.mk.inj same
  have stateEq := eq.1
  subst stateOut
  exact ⟨childTrace, valid, eq.2⟩

theorem canonical_public {base target : Word} {branch : BitVec 32} {s t l r : State}
    {left right : List InstructionObservation}
    (lEntry : Entry base target branch s) (rEntry : Entry base target branch t)
    (context : PublicEntry s t) (lDone : Completed base target branch s l left)
    (rDone : Completed base target branch t r right) : left = right := by
  obtain ⟨lt, lValid, rfl⟩ := lDone.result lEntry
  obtain ⟨rt, rValid, rfl⟩ := rDone.result rEntry
  exact reseed_public_trace lEntry rEntry context lValid rValid

end Discv5.Reseed.ARM64

namespace ARM64.discv5_reseed
open Discv5.Reseed.ARM64 Arm64 Crypto.ARM64.Imported

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · refine ⟨Discv5.Reseed.reference_spec, ?_⟩
    intro _ _ _ _ _ _ entry done
    obtain ⟨_, valid, _⟩ := done.result entry
    exact valid.key
  · intro _ _ _ _ _ _ entry done
    obtain ⟨_, valid, _⟩ := done.result entry
    exact ⟨valid.returnAddress, valid.abi⟩
  · intro _ _ _ _ _ _ entry done
    obtain ⟨_, valid, rfl⟩ := done.result entry
    exact ⟨valid.footprint, (reseed_fetched entry valid).audited, full_access_scope entry valid⟩
  · constructor
    · intro _ _ _ _ entry
      obtain ⟨out, trace, valid, done⟩ := canonical entry
      exact ⟨out, combinedTrace _ _ _ trace, done, valid.running, valid.returnAddress⟩
    · intro _ _ _ _ _ _ _ _ left right
      exact Prod.mk.inj (Option.some.inj (left.symm.trans right))
  · intro base target branch s serial trace entry done env tick actual cpu cells
    obtain ⟨_, valid, rfl⟩ := done.result entry
    obtain ⟨out, scheduled, outCPU, outCells⟩ :=
      (reseed_fetched entry valid).scheduled env (full_access_scope entry valid) tick actual cpu cells
    have returnPC : out.pc = s.readReg64 .x30 :=
      (congrArg State.pc outCPU).symm.trans valid.returnAddress
    have key : keyResult s out := by
      rw [keyResult, ← valid.key]
      apply Vector.ext
      intro i hi
      simp only [memoryBytes32, Vector.getElem_ofFn]
      unfold Memory.read8
      have inside := caller_region_contains_offset (keyRegion s) (key_region_valid entry) i hi
      have same := outCells _ (.inr (.inl inside))
      change serial.mem.cells (keyAddress s + BitVec.ofNat 64 i) =
        out.mem.cells (keyAddress s + BitVec.ofNat 64 i) at same
      rw [same]
    exact ⟨out, scheduled, outCPU, outCells,
      modeled_abi_of_projection actual s serial out cpu outCPU valid.abi, returnPC, key⟩
  · intro _ _ _ _ _ _ _ _ _ lEntry rEntry context lDone rDone
    exact canonical_public lEntry rEntry context lDone rDone
  · intro _ _ _ _ _ _ _ _ _ lEntry rEntry key entropy lDone rDone
    obtain ⟨_, lValid, _⟩ := lDone.result lEntry
    obtain ⟨_, rValid, _⟩ := rDone.result rEntry
    rw [lValid.key, rValid.key, key, entropy]
  · intro cost _ _ _ _ _ _ _ _ _ lEntry rEntry context lDone rDone
    rw [canonical_public lEntry rEntry context lDone rDone]
  · intro _ _ _ _ _ _ entry done
    obtain ⟨_, valid, rfl⟩ := done.result entry
    exact reseed_fetched entry valid


end ARM64.discv5_reseed
