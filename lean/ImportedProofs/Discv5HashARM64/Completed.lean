import ImportedProofs.Discv5HashARM64.NativeTrace

namespace Discv5.Hash.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Keccak256.ARM64 (roundCode callCode)

def digestLength (s : State) : Nat :=
  if selector s = 0#64 then (wholeCallCode (BitVec.ofNat 64 (count s))).length
  else (roundCode.map fun body => (callCode body (input s)).length).getD 0

def exitLength (s : State) : Nat := if selector s = 0#64 then 9 else 8

structure Completed (base copy sha keccak : Address) (calls : CallWords)
    (s out : State) (seen : CallTrace) : Prop where
  enteredLength : seen.entered.length = 19
  dispatchLength : seen.dispatched.length = 4
  digestLength : seen.digest.length = digestLength s
  returnLength : seen.returned.length = exitLength s
  observed : ∃ copied after,
    ObservedSteps (program base calls) s seen.entered (copyState s copy) ∧
    Discv5.Copy.ARM64.Completed (copyState s copy) copied seen.copied ∧
    ObservedSteps (program base calls) copied seen.dispatched (digestChild s copied sha keccak) ∧
    ObservedSteps (program base calls) (digestChild s copied sha keccak) seen.digest after ∧
    ObservedSteps (program base calls) after seen.returned out

theorem traced_completed {base copy sha keccak : Address} {calls : CallWords}
    {s out : State} {fpcr : BitVec 32} {seen : CallTrace}
    (entry : Entry base copy sha keccak calls s)
    (ran : TracedResult base copy sha keccak calls s out fpcr seen) :
    Completed base copy sha keccak calls s out seen := by
  obtain ⟨copied, after, entered, done, dispatched, imported, finish⟩ := ran.phases
  have len0 : seen.entered.length = 19 := by rw [ran.enteredSpec]; rfl
  have len1 : seen.dispatched.length = 4 := by rw [ran.dispatchSpec]; rfl
  have len2 : seen.returned.length = exitLength s := by
    rw [ran.returnSpec]
    by_cases choose : selector s = 0#64 <;> simp [exitTrace, exitLength, choose, returnTrace]
  refine ⟨len0, len1, ?_, len2, copied, after, entered, done, dispatched, ?_, finish⟩
  · cases imported with
    | sha256 choose imported =>
      obtain ⟨_, checked⟩ := imported.auditedTrace
      have size : (message s).bytes.size = count s := by simp [message, stackInput, input, count]
      simpa only [digestLength, if_pos choose, size] using checked.observationLength
    | keccak256 choose imported =>
      obtain ⟨body, binary, native, _⟩ := imported.native
      rw [native.observed_trace, digestLength, if_neg choose, binary]
      change (Crypto.Keccak256.ARM64.trace (callCode body (input s)) _).length = _
      have len (code : List Instr) (cpu : State) :
          (Crypto.Keccak256.ARM64.trace code cpu).length = code.length := by
        induction code generalizing cpu with
        | nil => rfl
        | cons i tail ih => simp [Crypto.Keccak256.ARM64.trace, ih]
      exact len _ _
  · cases imported with
    | sha256 choose imported =>
      have ⟨entry, loaded⟩ := sha_entry (keccak := keccak) entry.raw (entry.shaResources choose) done choose
      exact observed_sha entry loaded imported
    | keccak256 choose imported =>
      obtain ⟨body, binary, run, _⟩ := imported.native
      have prepared := (keccak_entry (sha := sha) entry.raw entry.keccakResources done choose).1
      obtain ⟨resources, separate⟩ := actual_call_entry prepared
      obtain ⟨_, _, _, _, _, _, path⟩ :=
        Crypto.Keccak256.ARM64.decoded_call_matches binary _ (message s) resources separate
      exact keccak_observed run path.permitted

theorem Completed.unique {base copy sha keccak : Address} {calls : CallWords}
    {s a b : State} {one two : CallTrace}
    (entry : Entry base copy sha keccak calls s)
    (first : Completed base copy sha keccak calls s a one)
    (second : Completed base copy sha keccak calls s b two) :
    a = b ∧ one = two := by
  obtain ⟨aCopy, aDigest, aBefore, aCopied, aDispatch, aHashed, aFinish⟩ := first.observed
  obtain ⟨bCopy, bDigest, bBefore, bCopied, bDispatch, bHashed, bFinish⟩ := second.observed
  obtain ⟨_, begin⟩ := observed_unique aBefore bBefore (first.enteredLength.trans second.enteredLength.symm)
  obtain ⟨_, _, _, _, _, _, sameCopy, _⟩ :=
    _root_.ARM64.discv5_copy.equal.termination _ (copy_entry entry.raw)
  have c₁ := sameCopy _ _ aCopied
  have c₂ := sameCopy _ _ bCopied
  have copyEq := c₁.1.trans c₂.1.symm
  have copyEvents := c₁.2.trans c₂.2.symm
  subst bCopy
  obtain ⟨_, digestEntry⟩ := observed_unique aDispatch bDispatch (first.dispatchLength.trans second.dispatchLength.symm)
  obtain ⟨rfl, digestEvents⟩ := observed_unique aHashed bHashed (first.digestLength.trans second.digestLength.symm)
  obtain ⟨finish, exit⟩ := observed_unique aFinish bFinish (first.returnLength.trans second.returnLength.symm)
  refine ⟨finish, ?_⟩
  cases one
  cases two
  congr

theorem Completed.result {base copy sha keccak : Address} {calls : CallWords}
    {s out : State} {seen : CallTrace}
    (entry : Entry base copy sha keccak calls s)
    (completed : Completed base copy sha keccak calls s out seen) :
    TracedResult base copy sha keccak calls s out 0#32 seen := by
  obtain ⟨_, _, ran⟩ := traced entry 0#32
  obtain ⟨rfl, rfl⟩ := completed.unique entry (traced_completed entry ran)
  exact ran

end Discv5.Hash.ARM64
