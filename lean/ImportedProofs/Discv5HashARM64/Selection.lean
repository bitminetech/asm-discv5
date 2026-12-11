import ImportedProofs.Discv5HashARM64.Encoded

namespace Discv5.Hash.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.Keccak256.ARM64 (runRoundCode)

theorem copy_exterior {base target : Address} {calls : CallWords} {s out : State}
    {events : List Discv5.Copy.ARM64.Observation}
    (entry : RawCopyEntry base target calls s)
    (done : Discv5.Copy.ARM64.Completed (copyState s target) out events)
    (a : Address) (outside : ¬(stackOwned s).Contains a) :
    out.mem.cells a = s.mem.cells a := by
  have memory := (_root_.ARM64.discv5_copy.equal.memorySafety _ _ _ (copy_entry entry) done).2.1
  have ⟨valid, owned⟩ := payload_valid entry.stack entry.limit
  have apart : ¬ Discv5.Copy.ARM64.Within (stackPayloadAddress s) (count s) a :=
    fun inside => outside (owned a (region_of_within (payloadRegion s) valid inside))
  exact (memory a apart).trans (prefix_exterior entry.stack outside)

theorem native_image_preserved {p : Program} {m n : Memory}
    (prior : p.CodeLoaded m) (same : CellsOnRange n m p.base p.code.length) : p.CodeLoaded n := by
  obtain ⟨aligned, fits, bytes⟩ := codeLoaded_iff.mp prior
  refine codeLoaded_iff.mpr ⟨aligned, fits, ?_⟩
  intro i hi
  have agreement := same i hi
  obtain ⟨code, perm, lazy⟩ := bytes i hi
  exact ⟨(read8_of_cell _ agreement).trans code,
    (by unfold Memory.perm at *; rw [agreement]; exact perm),
    (by unfold Memory.isLazyFree at *; rw [agreement]; exact lazy)⟩

theorem wrapper_bytes (base : Address) (calls : CallWords) : (program base calls).code.length = 132 := by
  rfl

theorem wrapper_after_copy {base target : Address} {calls : CallWords} {s out : State}
    {events : List Discv5.Copy.ARM64.Observation}
    (entry : RawCopyEntry base target calls s)
    (done : Discv5.Copy.ARM64.Completed (copyState s target) out events)
    (apart : (⟨base, 132⟩ : Region).Disjoint (stackOwned s)) :
    (program base calls).CodeLoaded out.mem := by
  apply native_image_preserved entry.wrapperLoaded
  intro i fit
  apply copy_exterior entry done
  intro stack
  apply apart _
  obtain ⟨_, bound, _⟩ := codeLoaded_iff.mp entry.wrapperLoaded
  have valid : (⟨base, 132⟩ : Region).Valid := by
    simpa only [wrapper_bytes, show (program base calls).base = base from rfl] using bound
  exact ⟨caller_region_contains_offset _ valid i ((wrapper_bytes base calls) ▸ fit), stack⟩

structure CopyReturn (initial out : State) : Prop where
  sp : out.sp = stackInputAddress initial
  digest : out.readReg64 .x19 = digestAddress initial
  selector : out.readReg64 .x20 = selector initial

theorem copy_return_registers {base target : Address} {calls : CallWords} {s out : State}
    {events : List Discv5.Copy.ARM64.Observation}
    (entry : RawCopyEntry base target calls s)
    (done : Discv5.Copy.ARM64.Completed (copyState s target) out events) :
    CopyReturn s out := by
  have kept := (_root_.ARM64.discv5_copy.equal.abi _ _ _ (copy_entry entry) done).2
  have sp := congrArg State.sp kept
  have digest := congrArg (fun st : State => st.readReg64 .x19) kept
  have select := congrArg (fun st : State => st.readReg64 .x20) kept
  change out.sp = (copyState s target).sp at sp
  simp (config := {decide := true}) [Discv5.Copy.ARM64.kept, State.readReg64, RegFile.read]
    at digest select
  have d : out.readReg64 .x19 = (copyState s target).readReg64 .x19 := digest
  have c : out.readReg64 .x20 = (copyState s target).readReg64 .x20 := select
  exact ⟨sp, d.trans (copyArgs_read s).2.2.2.1, c.trans (copyArgs_read s).2.2.2.2⟩

def digestArguments (s : State) : State :=
  ((s.writeReg64 .x0 s.sp).writeReg64 .x1 (s.readReg64 .x19)).setPC (s.pc + 8#64)

def digestArgumentWords (calls : CallWords) : List (BitVec 32) :=
  (words calls).drop 19 |>.take 2

theorem digest_arguments_step {base : Address} {calls : CallWords} {s : State}
    (pc : s.pc = base + 76#64) (loaded : (program base calls).CodeLoaded s.mem)
    (running : s.status = .Running) :
    Steps (program base calls) s (digestArguments s) ∧ (digestArguments s).pc = base + 84#64 := by
  have fixed : digestArgumentWords calls = [0x910003e0, 0xaa1303e1] := rfl
  have sequential : SequentialWords (digestArgumentWords calls) := by
    rw [fixed]
    apply sequentialWords_of_all
    decide +kernel
  have identity (i : Nat) (fit : i < (digestArgumentWords calls).length) :
      (digestArgumentWords calls)[i] = (words calls)[19 + i]! := by
    have small : i < 2 := fit
    have covered : 19+i < (words calls).length := by change 19+i < 33; omega
    simp only [digestArgumentWords, List.getElem_take, List.getElem_drop]
    rw [getElem!_pos (words calls) _ covered]
  have run : runWords (digestArgumentWords calls) s = some (digestArguments s) := by
    rw [fixed, runWords_decode]
    have decoded : [0x910003e0, 0xaa1303e1].mapM decode = some (dispatch.take 2) := by decide +kernel
    rw [decoded]
    simp (config := {decide := true}) [dispatch, runDecoded, execInstWithSvc, execAddSubImm,
      execLogicalShift, evalAddSub, evalLogical, shiftVal, shift64, State.readReg, State.writeReg,
      addWithCarry64_add, digestArguments, State.advancePC, State.setPC, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x19, BitVec.add_assoc]
  exact wrapper_sequential base calls (digestArgumentWords calls) s (digestArguments s) 19 sequential
    (by change 21 ≤ 33; decide) identity pc loaded run running

def selectDigest (s : State) : State :=
  (digestArguments s).setPC (s.pc + if s.readReg64 .x20 = 0 then 12#64 else 20#64)

theorem select_step {base : Address} {calls : CallWords} {s : State}
    (pc : s.pc = base + 76#64) (loaded : (program base calls).CodeLoaded s.mem)
    (running : s.status = .Running) :
    Steps (program base calls) s (selectDigest s) := by
  have ⟨prepared, nextPC⟩ := digest_arguments_step pc loaded running
  have fetch := wrapper_fetch base calls ⟨21, by decide⟩
  have decoded : decode ((words calls)[21]!) = some (.cbz .W64 true .x20 12#64) :=
    (show decode 0xb5000074#32 = _ from by decide +kernel)
  rw [decoded] at fetch
  change (program base calls).fetch (base + 84#64) = _ at fetch
  rw [← nextPC] at fetch
  have fetched := loaded_fetch_of_fetch (show (program base calls).CodeLoaded (digestArguments s).mem from loaded) fetch
  have retired := Step.exec (show (digestArguments s).status = .Running from running) fetched
  have native : (program base calls).evalInst (.cbz .W64 true .x20 12#64) (digestArguments s) =
      selectDigest s := by
    have same : runRoundCode dispatch s = selectDigest s := dispatch_effect s
    rw [← same]
    have prep : runRoundCode (dispatch.take 2) s = digestArguments s := by
      simp (config := {decide := true}) [dispatch, runRoundCode, execInstWithSvc, execAddSubImm,
        execLogicalShift, evalAddSub, evalLogical, shiftVal, shift64, State.readReg, State.writeReg,
        addWithCarry64_add, digestArguments, State.advancePC, State.setPC, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x19, BitVec.add_assoc]
    change execInstWithSvc noSyscalls (.cbz .W64 true .x20 12#64) (digestArguments s) =
      execInstWithSvc noSyscalls (.cbz .W64 true .x20 12#64) (runRoundCode (dispatch.take 2) s)
    rw [prep]
  exact steps_join prepared (.step (native ▸ retired) (.refl _))


def digestSite (s : State) : Fin 33 :=
  if selector s = 0#64 then 22 else 24

def digestTarget (s : State) (sha keccak : Address) : Address :=
  if selector s = 0#64 then sha else keccak

structure DigestRelocations (base sha keccak : Address) (calls : CallWords) : Prop where
  shaBranch : decode calls.sha = some (.bl (sha - (base + 88#64)))
  keccakBranch : decode calls.keccak = some (.bl (keccak - (base + 96#64)))

def digestChild (initial copied : State) (sha keccak : Address) : State :=
  callState (selectDigest copied) (digestTarget initial sha keccak)

theorem select_pc {s copied : State} {base : Address} (args : CopyReturn s copied)
    (resume : copied.pc = base + 76#64) :
    (selectDigest copied).pc = base + BitVec.ofNat 64 (4 * (digestSite s).val) := by
  change copied.pc + (if copied.readReg64 .x20 = 0 then 12#64 else 20#64) = _
  rw [args.selector, resume]
  by_cases zero : selector s = 0#64 <;>
    simp (config := {decide := true}) [digestSite, zero, BitVec.add_assoc]

theorem select_targets {s copied : State} {base sha keccak : Address} {calls : CallWords}
    (args : CopyReturn s copied) (resume : copied.pc = base + 76#64)
    (relocations : DigestRelocations base sha keccak calls) :
    decode ((words calls)[(digestSite s).val]!) =
      some (.bl (digestTarget s sha keccak - (selectDigest copied).pc)) := by
  have chosen := select_pc args resume
  rw [chosen]
  by_cases zero : selector s = 0#64
  · simp only [digestSite, digestTarget, if_pos zero]
    exact relocations.shaBranch
  · simp only [digestSite, digestTarget, if_neg zero]
    exact relocations.keccakBranch

theorem digest_call_step {s copied : State} {base sha keccak : Address} {calls : CallWords}
    (args : CopyReturn s copied) (resume : copied.pc = base + 76#64)
    (loaded : (program base calls).CodeLoaded copied.mem)
    (running : copied.status = .Running)
    (relocations : DigestRelocations base sha keccak calls) :
    Steps (program base calls) copied (digestChild s copied sha keccak) := by
  have dispatch := select_step resume loaded running
  have child := wrapper_call base calls (digestSite s) (selectDigest copied) (digestTarget s sha keccak)
    (select_pc args resume) (show (program base calls).CodeLoaded (selectDigest copied).mem from loaded)
    (show (selectDigest copied).status = .Running from running) (select_targets args resume relocations)
  exact steps_join dispatch (.step child (.refl _))

theorem digest_child_registers {s copied : State} (args : CopyReturn s copied) (sha keccak : Address) :
    let child := digestChild s copied sha keccak
    child.pc = digestTarget s sha keccak ∧
    child.sp = stackInputAddress s ∧
    child.readReg64 .x0 = stackInputAddress s ∧
    child.readReg64 .x1 = digestAddress s ∧
    child.mem = copied.mem ∧ child.status = copied.status := by
  refine ⟨rfl, args.sp, ?_, ?_, rfl, rfl⟩
  · change (digestChild s copied sha keccak).readReg64 .x0 = stackInputAddress s
    rw [← args.sp]
    rfl
  · change (digestChild s copied sha keccak).readReg64 .x1 = digestAddress s
    rw [← args.digest]
    rfl

end Discv5.Hash.ARM64
