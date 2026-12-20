import ImportedProofs.Discv5HashARM64.PublicCallees

namespace Discv5.Hash.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.ARM64.SHA256 (LinkedCall)
open Crypto.Keccak256.ARM64 (instruction_limit)
open EthLib.Cryptography.Hash.Keccak (RATE_256)

structure CallTrace where
  entered : List InstructionObservation
  copied : List Discv5.Copy.ARM64.Observation
  dispatched : List InstructionObservation
  digest : List InstructionObservation
  returned : List InstructionObservation

def CallTrace.length (seen : CallTrace) : Nat :=
  seen.entered.length + seen.copied.length + seen.dispatched.length + seen.digest.length + seen.returned.length

def enterTrace (base target : Address) (s : State) : List InstructionObservation :=
  prefixTrace base s.sp ++ [observation (base + 72#64) target (stackInputAddress s) (stackInputAddress s)]

def dispatchTrace (base sha keccak : Address) (s : State) : List InstructionObservation :=
  selectorTrace (base + 76#64) (stackInputAddress s) sha keccak (selector s)

def exitTrace (base : Address) (s : State) : List InstructionObservation :=
  let restored := returnTrace (base + 100#64) (stackInputAddress s) (s.readReg64 .lr)
  if selector s = 0#64 then observation (base + 92#64) (base + 100#64)
    (stackInputAddress s) (stackInputAddress s) :: restored else restored

inductive DigestExecution (sha keccak : Address) (s copied : State) (fpcr : BitVec 32) :
    State → List InstructionObservation → Prop where
  | sha256 {after events} (choice : selector s = 0#64)
      (run : LinkedCall sha (digestChild s copied sha keccak) (message s) 328 fpcr after events) :
      DigestExecution sha keccak s copied fpcr after events
  | keccak256 {after events} (choice : selector s ≠ 0#64)
      (run : LinkedKeccak keccak (digestChild s copied sha keccak) (message s) after events) :
      DigestExecution sha keccak s copied fpcr after events

structure TracedResult (base copy sha keccak : Address) (calls : CallWords)
    (s out : State) (fpcr : BitVec 32) (seen : CallTrace) : Prop where
  result : SerialResult base calls s out
  enteredSpec : seen.entered = enterTrace base copy s
  dispatchSpec : seen.dispatched = dispatchTrace base sha keccak s
  returnSpec : seen.returned = exitTrace base s
  phases : ∃ copied after,
    ObservedSteps (program base calls) s seen.entered (copyState s copy) ∧
    Discv5.Copy.ARM64.Completed (copyState s copy) copied seen.copied ∧
    ObservedSteps (program base calls) copied seen.dispatched (digestChild s copied sha keccak) ∧
    DigestExecution sha keccak s copied fpcr after seen.digest ∧
    ObservedSteps (program base calls) after seen.returned out

theorem copy_resume_at {base target : Address} {calls : CallWords} {s copied : State}
    {events : List Discv5.Copy.ARM64.Observation}
    (entry : RawCopyEntry base target calls s)
    (done : Discv5.Copy.ARM64.Completed (copyState s target) copied events) :
    copied.pc = base + 76#64 := by
  have pc := done.2.1
  change copied.pc = s.pc + 72#64 + 4#64 at pc
  rw [entry.atBase, BitVec.add_assoc] at pc
  exact pc

theorem observed_dispatch {base target sha keccak : Address} {calls : CallWords} {s copied : State}
    {events : List Discv5.Copy.ARM64.Observation}
    (entry : Entry base target sha keccak calls s)
    (done : Discv5.Copy.ARM64.Completed (copyState s target) copied events) :
    ObservedSteps (program base calls) copied (dispatchTrace base sha keccak s)
      (digestChild s copied sha keccak) := by
  have resume := copy_resume_at entry.raw done
  have run := observed_digest_entry (copy_return_registers entry.raw done) resume
    (wrapper_after_copy entry.raw done entry.wrapperSeparate) done.2.2 entry.relocations
  simpa only [dispatchTrace, resume] using run

theorem traced {base copy sha keccak : Address} {calls : CallWords} {s : State}
    (entry : Entry base copy sha keccak calls s) (fpcr : BitVec 32) :
    ∃ out seen, TracedResult base copy sha keccak calls s out fpcr seen := by
  have entered : ObservedSteps (program base calls) s (enterTrace base copy s) (copyState s copy) := by
    simpa only [enterTrace, entry.raw.atBase] using observed_copy_entry entry.raw
  by_cases chooseSHA : selector s = 0#64
  · obtain ⟨copied, copyEvents, after, events, out, copyDone, imported, returned, ran, pc, _, live,
      abi, status, digest, outside⟩ :=
      sha_branch_result entry.raw (entry.shaResources chooseSHA) entry.relocations entry.wrapperSeparate entry.wrapperDigest chooseSHA fpcr
    refine ⟨out, ⟨enterTrace base copy s, copyEvents, dispatchTrace base sha keccak s, events, exitTrace base s⟩,
      ⟨ran, pc, live, status, abi, digest, outside⟩, rfl, rfl, rfl,
      copied, after, entered, copyDone, observed_dispatch entry copyDone, .sha256 chooseSHA imported, ?_⟩
    simpa only [exitTrace, if_pos chooseSHA] using returned
  · obtain ⟨copied, copyEvents, after, events, out, copyDone, imported, returned, ran, pc, _, live,
      abi, status, digest, outside⟩ :=
      keccak_branch_result entry.raw entry.keccakResources entry.relocations entry.wrapperSeparate entry.wrapperDigest
        entry.wrapperKeccak chooseSHA fpcr
    refine ⟨out, ⟨enterTrace base copy s, copyEvents, dispatchTrace base sha keccak s, events, exitTrace base s⟩,
      ⟨ran, pc, live, status, abi, digest, outside⟩, rfl, rfl, rfl,
      copied, after, entered, copyDone, observed_dispatch entry copyDone, .keccak256 chooseSHA imported, ?_⟩
    simpa only [exitTrace, if_neg chooseSHA] using returned

theorem trace_public {base copy sha keccak : Address} {calls : CallWords} {s t sOut tOut : State}
    {sEvents tEvents : CallTrace} {sFP tFP : BitVec 32}
    (left : Entry base copy sha keccak calls s) (right : Entry base copy sha keccak calls t)
    (same : PublicEq s t)
    (sRan : TracedResult base copy sha keccak calls s sOut sFP sEvents)
    (tRan : TracedResult base copy sha keccak calls t tOut tFP tEvents) :
    sEvents = tEvents := by
  have enterSame : sEvents.entered = tEvents.entered := by
    rw [sRan.enteredSpec, tRan.enteredSpec]
    simp [enterTrace, stackInputAddress, same.stack]
  have dispatchSame : sEvents.dispatched = tEvents.dispatched := by
    rw [sRan.dispatchSpec, tRan.dispatchSpec]
    simp [dispatchTrace, stackInputAddress, same.stack, same.selector]
  have finishSame : sEvents.returned = tEvents.returned := by
    rw [sRan.returnSpec, tRan.returnSpec]
    simp [exitTrace, stackInputAddress, same.selector, same.stack, same.returnAddress]
  obtain ⟨sCopied, sAfter, _, sDone, _, shaOrKeccak, _⟩ := sRan.phases
  obtain ⟨tCopied, tAfter, _, tDone, _, shaOrKeccakB, _⟩ := tRan.phases
  have copySame := copy_public left.raw right.raw same sDone tDone
  have digestSame : sEvents.digest = tEvents.digest := by
    cases shaOrKeccak with
    | sha256 choose digestA =>
      cases shaOrKeccakB with
      | sha256 _ digestB =>
        exact sha_public left.raw right.raw same sDone tDone (left.shaResources choose)
          (right.shaResources (same.selector.symm.trans choose)) choose digestA digestB
      | keccak256 reject _ => exact False.elim (reject (same.selector.symm.trans choose))
    | keccak256 reject digestA =>
      cases shaOrKeccakB with
      | sha256 choose _ => exact False.elim (reject (same.selector.trans choose))
      | keccak256 _ digestB =>
        exact keccak_public left.raw right.raw same sDone tDone left.keccakResources right.keccakResources reject digestA digestB
  cases sEvents
  cases tEvents
  congr

def digestBound (s : State) : Nat :=
  if selector s = 0#64 then 512 + 4000 * ((count s + 8) / 64 + 1)
  else 8208 + 7351 * (count s / RATE_256)

def instructionBound (s : State) : Nat := 36 + 5 * count s + digestBound s

private theorem native_trace_length (code : List Instr) (s : State) :
    (Crypto.Keccak256.ARM64.trace code s).length = code.length := by
  induction code generalizing s with
  | nil => rfl
  | cons i rest ih => simp [Crypto.Keccak256.ARM64.trace, ih]

theorem traced_bounded {base copy sha keccak : Address} {calls : CallWords} {s out : State}
    {fpcr : BitVec 32} {seen : CallTrace} (entry : Entry base copy sha keccak calls s)
    (run : TracedResult base copy sha keccak calls s out fpcr seen) :
    seen.length ≤ instructionBound s := by
  obtain ⟨copied, after, _, copyDone, _, imported, _⟩ := run.phases
  have copyBound : seen.copied.length ≤ 5 * count s + 4 := by
    obtain ⟨_, _, _, _, _, bound, unique, _⟩ :=
      _root_.ARM64.discv5_copy.equal.termination _ (copy_entry entry.raw)
    rw [(unique _ _ copyDone).2]
    exact bound
  have sameCount : (message s).bytes.size = count s := by simp [message, stackInput, input, count]
  have hashBound : seen.digest.length ≤ digestBound s := by
    cases imported with
    | sha256 choose imported =>
      obtain ⟨_, audited⟩ := imported.auditedTrace
      simpa only [digestBound, if_pos choose, ← sameCount] using audited.instructionBound
    | keccak256 choose imported =>
      obtain ⟨body, code, fetched, _⟩ := imported.native
      rw [fetched.observed_trace, native_trace_length, digestBound, if_neg choose, ← sameCount, ← show
        (message s).bytes.size = (message s).bytes.size from rfl]
      exact instruction_limit code (message s).bytes
  have enterLength : seen.entered.length = 19 := by rw [run.enteredSpec]; rfl
  have dispatchLength : seen.dispatched.length = 4 := by rw [run.dispatchSpec]; rfl
  have returnLength : seen.returned.length ≤ 9 := by
    rw [run.returnSpec]
    by_cases choose : selector s = 0#64 <;> simp [exitTrace, choose, returnTrace]
  unfold CallTrace.length instructionBound
  omega

end Discv5.Hash.ARM64
