import Proofs.Discv5ShellSendARM64MacOSNative
import Proofs.Discv5ShellEndpointARM64Words

namespace Discv5.ShellSend.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr (sockaddr)
open Discv5.ENREndpoint.ARM64 (write32_bytes read32_same read64_same)
open Discv5.Copy.ARM64 (writeBytes_outside writeBytes_perm)

set_option maxRecDepth 6500
set_option maxHeartbeats 5500000

theorem errnoWriteOutside (r : Region) (valid : r.Valid) (size : r.size = 4)
    (m : Memory) (value : BitVec 32) {p : Address} (outside : ¬r.Contains p) :
    (m.write32 r.base value).cells p = m.cells p := by
  rw [write32_bytes]
  apply writeBytes_outside
  rintro ⟨i, bound, rfl⟩
  exact outside (Discv5.Bucket.ARM64.offset_in valid (size.symm ▸ (show i < 4 from bound)))

theorem errnoWritten {loader table socket act s} {t : State}
    (entry : Entry loader table socket act s) (value : BitVec 32)
    {p : Address} (thread : ¬(errnoStorage loader).Contains p)
    (legacy : ¬(legacyErrnoStorage loader).Contains p) :
    (failedErrno loader t.mem value).cells p = t.mem.cells p :=
  (errnoWriteOutside _ (entry.valid (errnoStorage loader) (by simp)) rfl _ _ thread).trans
    (errnoWriteOutside _ entry.legacyErrnoValid rfl _ _ legacy)

theorem tlsSeparate {loader table socket act s} (entry : Entry loader table socket act s)
    {p : Address} (writable : writable s p) : ¬(errnoStorage loader).Contains p := by
  intro hit
  have sep := entry.separateWritable
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at sep
  rcases writable with frameHit | eventHit
  · exact (sep.1 _ (.inr rfl)) _ frameHit hit
  · exact (sep.2.1 _ (by simp)) _ eventHit hit

private theorem legacySeparate {loader table socket act s} (entry : Entry loader table socket act s)
    {p : Address} (owned : writable s p) : ¬(legacyErrnoStorage loader).Contains p := by
  rcases owned with frameHit | eventHit
  · exact entry.legacyErrnoApart (frame s) (by simp) p frameHit
  · exact entry.legacyErrnoApart (eventStorage s) (by simp) p eventHit

def errnoBranch (s t : State) : State := t.setPC (sitePC s.pc 31)

theorem failureMemory (loader : Loader) (env : Environment) (t : State) (code : UInt32)
    (failed : env.completion = .rejected code) :
    (sendReturn loader env t).mem = failedErrno loader t.mem code.toBitVec := by
  simp [sendReturn, failed, Volatile.return, State.setMem]

theorem failureFrame {loader table socket dest payload s t trace}
    (entry : Entry loader table socket (.send dest payload) s)
    (atSend : SendBoundary loader env socket dest payload s t trace)
    {code : UInt32} (failed : env.completion = .rejected code) :
    MemoryFrame loader s (sendReturn loader env t) := by
  have cells := failureMemory loader env t code failed
  refine ⟨?_, ?_, ?_⟩
  · intro p away
    rw [cells, errnoWritten entry code.toBitVec (fun h => away (.inr (.inl h))) (fun h => away (.inr (.inr h)))]
    exact atSend.frame.1 p away
  · intro p
    rw [cells]
    simp only [failedErrno, write32_bytes, writeBytes_perm]
    exact atSend.frame.2.1 p
  · intro p n h
    rw [cells]
    unfold failedErrno Memory.write32
    repeat apply Discv5.Model.NodeRemove.ARM64.write8_canRead
    exact atSend.frame.2.2 p n h

theorem errnoBranchWalk {loader table socket dest payload s t trace}
    (entry : Entry loader table socket (.send dest payload) s)
    (atSend : SendBoundary loader env socket dest payload s t trace)
    {code : UInt32} (failed : env.completion = .rejected code) :
    Replay env loader s.pc (continuation s) .pending (sendReturn loader env t)
      [.ordinary ⟨sitePC s.pc 30, none, none⟩] [] .pending (errnoBranch s (sendReturn loader env t)) := by
  let ret := sendReturn loader env t
  have frame : MemoryFrame loader s ret := failureFrame entry atSend failed
  have live : ret.status = .Running := by simpa [ret, sendReturn, failed, Volatile.return, State.setMem] using atSend.live
  have pc := normalReplyPC env loader s t atSend.link
  have sign : (ret.readReg64 .x0)[63] = true := by
    simp [ret, sendReturn, failed, Volatile.return, State.setMem, reply, State.readReg64, RegFile.read]
  have step : (program s.pc).evalInst instructions[30]! ret = errnoBranch s ret := by
    change (if (ret.readReg64 .x0)[63] == false then _ else ret.setPC (ret.pc + 4#64)) = _
    rw [sign, pc]
    change ret.setPC (sitePC s.pc 30 + 4#64) = _
    rw [show sitePC s.pc 30 + 4#64 = sitePC s.pc 31 from
      Discv5.ShellSockaddr.ARM64.site_advance _ _]
    rfl
  have walk := retire entry env .pending ⟨30, by decide⟩ frame live pc step
  change Replay env loader s.pc (continuation s) .pending ret [.ordinary ⟨ret.pc, none, none⟩]
    [] .pending _ at walk
  rw [pc] at walk
  exact walk

theorem absentAtErrnoSlot {loader table socket act s} (entry : Entry loader table socket act s)
    {i : Nat} (fit : i < 8) :
    ¬(errnoStorage loader).Contains (gotSlot s.pc .errno + BitVec.ofNat 64 i) := by
  intro hit
  have member := slotMember s .errno
  have valid := entry.valid _ (List.mem_append_left _ (List.mem_append_right _ member))
  have there := Discv5.Bucket.ARM64.offset_in valid fit
  exact entry.disjointWrites (errnoStorage loader) (by simp) _
    (List.mem_append_left _ (List.mem_append_right _ member)) _ there hit

theorem preserveErrno {loader table socket act s u} (_entry : Entry loader table socket act s)
    (env : Environment) :
    (importState loader env s .errno u).mem.read32 loader.threadErrno = u.mem.read32 loader.threadErrno := rfl

theorem errnoWord {loader table socket act s u} (entry : Entry loader table socket act s)
    (env : Environment) (phase : ErrorState)
    (stable : MemoryFrame loader s u) (live : u.status = .Running)
    (pc : u.pc = sitePC s.pc 32) (pointer : u.readReg64 .x0 = loader.threadErrno)
    {code : UInt32} (value : u.mem.read32 loader.threadErrno = code.toBitVec) :
    Replay env loader s.pc (continuation s) phase u
      [.ordinary ⟨sitePC s.pc 32, some (loader.threadErrno, 4), none⟩,
       .ordinary ⟨sitePC s.pc 33, none, none⟩] [] phase
      (regAt s 34 9 (code.toBitVec.zeroExtend 64) (regAt s 33 0 (code.toBitVec.zeroExtend 64) u)) := by
  let first := regAt s 33 0 (code.toBitVec.zeroExtend 64) u
  have readable : u.mem.canRead (u.readReg64 (.gpr 0) + 0#64) 4 = true := by
    change u.mem.canRead (u.readReg64 .x0 + 0#64) 4 = true
    rw [pointer, BitVec.add_zero]
    exact stable.2.2 _ _ (entry.read (errnoStorage loader) (by simp))
  have eval32 : (program s.pc).evalInst instructions[32]! u = first := by
    refine (Discv5.ShellSockaddr.ARM64.eval_load32 .macos s.pc u 0 0 0 readable).trans ?_
    rw [show u.readReg64 (.gpr 0) = loader.threadErrno from pointer, show (0 : Address) = 0#64 from rfl, BitVec.add_zero, value]
    exact reg_next s u 32 0 _ pc
  have eval33 : (program s.pc).evalInst instructions[33]! first =
      regAt s 34 9 (code.toBitVec.zeroExtend 64) first := by
    change execLogicalShift .W32 .ORR (.gpr 9) .xzr .x0 .LSL 0 first = _
    refine Eq.trans ?_ (reg_next s first 33 9 _ rfl)
    have x0 : first.readReg64 .x0 = code.toBitVec.zeroExtend 64 := by
      simp [first, regAt, Discv5.ShellSockaddr.ARM64.writeAt, State.writeReg64, State.setPC, State.readReg64,
        RegFile.read, RegFile.write]
    simp [execLogicalShift, evalLogical, shiftVal, State.readReg, State.writeReg,
      State.readReg32, shift32, show first.readReg64 .xzr = 0 from rfl, x0,
      BitVec.truncate, BitVec.zeroExtend]
  have load := retire entry env phase ⟨32, by decide⟩ stable live pc eval32
  have mv := retire entry env phase (u := first) ⟨33, by decide⟩ stable live rfl eval33
  change Replay env loader s.pc (continuation s) phase u
    [.ordinary ⟨u.pc, some (u.readReg64 .x0 + 0#64, 4), none⟩] [] phase _ at load
  rw [pc, pointer, BitVec.add_zero] at load
  exact load.append mv

def failedTrace (loader : Loader) (s : State) (before : List Observation) (call : SendCall) :
    List Observation :=
  before ++ [Observation.send (loader.api .sendto) call] ++
    [.ordinary ⟨sitePC s.pc 30, none, none⟩] ++ [.ordinary ⟨sitePC s.pc 31, none, none⟩] ++
    importTrace loader s .errno ++ [.errno (loader.api .errno) loader.threadErrno] ++
    [.ordinary ⟨sitePC s.pc 32, some (loader.threadErrno, 4), none⟩,
      .ordinary ⟨sitePC s.pc 33, none, none⟩] ++ eventWriteTrace s ++ epilogueTrace s

private theorem errnoReturnPC (env : Environment) (loader : Loader) (api : State)
    (base : Address) (lr : api.readReg64 .lr = importResume base .errno) :
    (env.errnoClobber.return loader.threadErrno api).pc = sitePC base 32 := lr

private theorem errnoBranchABI (s t : State) (loader : Loader) (env : Environment) :
    (errnoBranch s (sendReturn loader env t)).status = t.status ∧
    (errnoBranch s (sendReturn loader env t)).sp = t.sp ∧
    (errnoBranch s (sendReturn loader env t)).readReg64 (.gpr 21) = t.readReg64 (.gpr 21) := by
  unfold sendReturn
  split <;> exact ⟨rfl, rfl, rfl⟩

private theorem errnoCallLink (s t : State) :
    (atImport s .errno t).readReg64 .lr = importResume s.pc .errno := rfl

private theorem errnoResultPointer (env : Environment) (loader : Loader) (api : State) :
    (env.errnoClobber.return loader.threadErrno api).readReg64 .x0 = loader.threadErrno := rfl

private theorem errnoPreservesEventRegister (env : Environment) (loader : Loader) (s branch : State)
    (value : Address) :
    let api := importState loader env s .errno (atImport s .errno branch)
    let resume := env.errnoClobber.return loader.threadErrno api
    (regAt s 34 9 value (regAt s 33 0 value resume)).readReg64 (.gpr 21) =
      branch.readReg64 (.gpr 21) := rfl

private theorem errnoInvocation {loader table socket act s branch}
    (entry : Entry loader table socket act s) (env : Environment)
    (stable : MemoryFrame loader s branch) (live : branch.status = .Running)
    (sp : branch.sp = (frame s).base) (pc : branch.pc = sitePC s.pc 31)
    (slot : branch.mem.read64 (gotSlot s.pc .errno) = importTarget loader s.pc .errno) :
    let api := importState loader env s .errno (atImport s .errno branch)
    let resume := env.errnoClobber.return loader.threadErrno api
    Replay env loader s.pc (continuation s) .pending branch
      ([.ordinary ⟨sitePC s.pc 31, none, none⟩] ++ importTrace loader s .errno ++
        [.errno (loader.api .errno) loader.threadErrno]) [] .reported resume ∧
      resume.status = .Running ∧ resume.pc = sitePC s.pc 32 ∧ resume.sp = (frame s).base := by
  let stub := atImport s .errno branch
  let api := importState loader env s .errno stub
  have bl := callerBL entry env .pending .errno stable pc live
  have lr := errnoCallLink s branch
  have jump := executeImport entry env .pending .errno (u := stub) stable rfl live sp lr slot
  have apiPC : api.pc = loader.api .errno := importPC _ _ _ _ _
  have apiLR : api.readReg64 .lr = importResume s.pc .errno := (importLink _ _ _ _ _).trans lr
  have apiLive : api.status = .Running := (importLive _ _ _ _ _).trans live
  have away : api.pc ≠ continuation s := by
    rw [apiPC]
    intro same
    have h := entry.distinctReturns
    simp [same] at h
  let resume := env.errnoClobber.return loader.threadErrno api
  have called : Replay env loader s.pc (continuation s) .pending api [.errno api.pc loader.threadErrno]
      [] .reported resume := .errno apiLive away apiPC apiLR (.done _ _)
  rw [apiPC] at called
  have walk := (bl.append jump).append called
  rw [List.nil_append] at walk
  exact ⟨by simpa only [List.nil_append] using walk, apiLive,
    errnoReturnPC env loader api s.pc apiLR, importSP s stub env loader .errno sp⟩

private theorem composeErrnoTail {env loader base cont s mid resume finish}
    {seen invocation words : List Observation} {sent}
    (headWalk : Replay env loader base cont .idle s seen sent .pending mid)
    (call : Replay env loader base cont .pending mid invocation [] .reported resume)
    (read : Replay env loader base cont .reported resume words [] .reported finish) :
    Replay env loader base cont .idle s (seen ++ (invocation ++ words)) sent .reported finish := by
  have run := headWalk.append (call.append read)
  rw [List.nil_append, List.append_nil] at run
  exact run

private theorem finishErrnoTail {loader table socket act s resume trace sent}
    (entry : Entry loader table socket act s) (env : Environment) (code : UInt32)
    (walk : Replay env loader s.pc (continuation s) .idle s trace sent .reported
      (regAt s 34 9 (code.toBitVec.zeroExtend 64) (regAt s 33 0 (code.toBitVec.zeroExtend 64) resume)))
    (stable : MemoryFrame loader s resume) (live : resume.status = .Running)
    (sp : resume.sp = (frame s).base)
    (kept : Saved s resume) (output : encodeEvent s resume {})
    (eventReg : resume.readReg64 (.gpr 21) = (eventStorage s).base) :
    ∃ u, Returned env loader s u ((trace ++ eventWriteTrace s) ++ epilogueTrace s)
      sent {error := UInt64.ofNat code.toNat} := by
  have word : (regAt s 34 9 (code.toBitVec.zeroExtend 64) (regAt s 33 0 (code.toBitVec.zeroExtend 64) resume)).readReg64
      (.gpr 9) = (UInt64.ofNat code.toNat).toBitVec := by
    change code.toBitVec.zeroExtend 64 = _
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.zeroExtend]
  have finished := finishesError entry env .reported walk stable kept live sp rfl eventReg
    (UInt64.ofNat code.toNat) word output
  exact ⟨_, finished⟩

private def errnoResume (env : Environment) (loader : Loader) (s branch : State) : State :=
  env.errnoClobber.return loader.threadErrno (importState loader env s .errno (atImport s .errno branch))

private theorem errnoResumeMem (env : Environment) (loader : Loader) (s branch : State) :
    (errnoResume env loader s branch).mem = branch.mem := rfl

private theorem errnoResumeFrame (env : Environment) {loader : Loader} {s branch : State}
    (stable : MemoryFrame loader s branch) : MemoryFrame loader s (errnoResume env loader s branch) := stable

private theorem errnoReadReplay {loader table socket act s branch} (entry : Entry loader table socket act s)
    (env : Environment) (stable : MemoryFrame loader s branch) (code : UInt32)
    (live : (errnoResume env loader s branch).status = .Running)
    (pc : (errnoResume env loader s branch).pc = sitePC s.pc 32)
    (value : branch.mem.read32 loader.threadErrno = code.toBitVec) :
    Replay env loader s.pc (continuation s) .reported (errnoResume env loader s branch)
      [.ordinary ⟨sitePC s.pc 32, some (loader.threadErrno, 4), none⟩,
       .ordinary ⟨sitePC s.pc 33, none, none⟩] [] .reported
      (regAt s 34 9 (code.toBitVec.zeroExtend 64)
        (regAt s 33 0 (code.toBitVec.zeroExtend 64) (errnoResume env loader s branch))) :=
  errnoWord entry env .reported (errnoResumeFrame env stable) live pc
    (errnoResultPointer env loader (importState loader env s .errno (atImport s .errno branch)))
    ((congrArg (fun m : Memory => m.read32 loader.threadErrno) (errnoResumeMem env loader s branch)).trans value)

private theorem errnoTail {loader table socket act s branch trace sent}
    (entry : Entry loader table socket act s) (env : Environment)
    (headWalk : Replay env loader s.pc (continuation s) .idle s trace sent .pending branch)
    (stable : MemoryFrame loader s branch) (saved : Saved s branch)
    (event : encodeEvent s branch {}) (live : branch.status = .Running)
    (sp : branch.sp = (frame s).base) (pc : branch.pc = sitePC s.pc 31)
    (eventAddress : branch.readReg64 (.gpr 21) = (eventStorage s).base)
    (slot : branch.mem.read64 (gotSlot s.pc .errno) = importTarget loader s.pc .errno)
    {code : UInt32} (errnoSet : branch.mem.read32 loader.threadErrno = code.toBitVec) :
    ∃ u, Returned env loader s u
      ((trace ++ ([.ordinary ⟨sitePC s.pc 31, none, none⟩] ++ importTrace loader s .errno ++
        [.errno (loader.api .errno) loader.threadErrno]) ++
        [.ordinary ⟨sitePC s.pc 32, some (loader.threadErrno, 4), none⟩,
          .ordinary ⟨sitePC s.pc 33, none, none⟩]) ++ eventWriteTrace s ++ epilogueTrace s)
      sent {error := UInt64.ofNat code.toNat} := by
  obtain ⟨invocation, readLive, readPC, apiSp⟩ := errnoInvocation entry env stable live sp pc slot
  have words := errnoReadReplay entry env stable code readLive readPC errnoSet
  let resume := errnoResume env loader s branch
  have apiFrame : MemoryFrame loader s resume := errnoResumeFrame env stable
  have run := composeErrnoTail headWalk invocation words
  have kept : Saved s resume := importSaved entry env .errno (u := atImport s .errno branch) saved
  have output : encodeEvent s resume {} := importEvent entry env .errno (u := atImport s .errno branch) event
  have eventReg : resume.readReg64 (.gpr 21) = (eventStorage s).base :=
    (errnoPreservesEventRegister env loader s branch 0).trans eventAddress
  obtain ⟨u, finished⟩ := finishErrnoTail entry env code run apiFrame readLive apiSp kept output eventReg
  exact ⟨u, by simpa only [List.append_assoc] using finished⟩

theorem failure {loader table socket dest payload s t trace}
    (entry : Entry loader table socket (.send dest payload) s)
    (atSend : SendBoundary loader env socket dest payload s t trace) {code : UInt32}
    (failed : env.completion = .rejected code) :
    ∃ u events, Returned env loader s u events [transferred env.completion t]
      {error := UInt64.ofNat code.toNat} ∧ events.length ≤ 91 ∧ events = failedTrace loader s trace (arguments t) := by
  have writeTLS : t.mem.canWrite loader.threadErrno 4 = true := by
    have allowed := write_permission atSend.frame (entry.write (errnoStorage loader) (by simp))
      (off := 0) (width := 4) (by change 4 ≤ 4; decide)
    simpa only [BitVec.add_zero] using allowed
  have writeLegacy := write_permission atSend.frame (r := legacyErrnoStorage loader) entry.legacyErrnoWritable
    (off := 0) (width := 4) (by change 4 ≤ 4; decide)
  have native := sendReturns entry atSend (fun _ => ⟨writeTLS, by simpa using writeLegacy⟩)
  have phase : errorAfter env.completion = .pending := by simp [failed, errorAfter]
  rw [phase] at native
  let branch := errnoBranch s (sendReturn loader env t)
  have stable : MemoryFrame loader s branch := failureFrame entry atSend failed
  have tlsMem : branch.mem = failedErrno loader t.mem code.toBitVec :=
    failureMemory loader env t code failed
  have branchABI := errnoBranchABI s t loader env
  have live : branch.status = .Running := branchABI.1.trans atSend.live
  have sp : branch.sp = (frame s).base := branchABI.2.1.trans atSend.stack
  have saved : Saved s branch := by
    intro p inside
    rw [show branch.mem.cells p = _ from congrArg (fun m : Memory => m.cells p) tlsMem]
    exact (errnoWritten entry code.toBitVec (tlsSeparate entry (.inl (savedInside s p inside)))
      (legacySeparate entry (.inl (savedInside s p inside)))).trans
      (atSend.saved p inside)
  have event : encodeEvent s branch {} := by
    have unchanged (off : Nat) (fit : off + 8 ≤ 24) :
        branch.mem.read64 ((eventStorage s).base + BitVec.ofNat 64 off) =
          t.mem.read64 ((eventStorage s).base + BitVec.ofNat 64 off) := by
      apply read64_same
      intro i hi
      rw [tlsMem]
      have own : writable s ((eventStorage s).base + BitVec.ofNat 64 off + BitVec.ofNat 64 i) :=
        .inr (offset_span (entry.validData (eventStorage s) (by simp)) fit i hi)
      exact errnoWritten entry code.toBitVec (tlsSeparate entry own) (legacySeparate entry own)
    have size := unchanged 0 (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at size
    exact ⟨size.trans atSend.initializedEvent.1, (unchanged 8 (by decide)).trans atSend.initializedEvent.2.1,
      (unchanged 16 (by decide)).trans atSend.initializedEvent.2.2⟩
  have errnoSet : branch.mem.read32 loader.threadErrno = code.toBitVec := by
    rw [tlsMem]
    exact Discv5.ShellEndpoint.ARM64.read32_written _ _ _
  have slot : branch.mem.read64 (gotSlot s.pc .errno) = importTarget loader s.pc .errno := by
    rw [← atSend.errnoSlot]
    apply read64_same
    intro i hi
    rw [tlsMem]
    have member := slotMember s .errno
    have inData := List.mem_append_right (executableRegions s) member
    have valid := entry.valid _ (List.mem_append_left _ inData)
    exact errnoWritten entry code.toBitVec (absentAtErrnoSlot entry hi)
      (entry.legacyErrnoApart _ (List.mem_append_left _ inData) _
        (Discv5.Bucket.ARM64.offset_in valid hi))
  have headWalk := (atSend.walk.append native).append (errnoBranchWalk entry atSend failed)
  have address := branchABI.2.2.trans atSend.eventReg
  obtain ⟨u, finished⟩ := errnoTail entry env headWalk stable saved event live sp rfl address slot errnoSet
  refine ⟨_, _, by simpa only [List.nil_append, List.append_nil] using finished, ?_, ?_⟩
  · have bound := atSend.bound
    simp [importTrace, stubTrace, epilogueTrace, eventWriteTrace]
    omega
  · unfold failedTrace
    rw [atSend.target]
    simp only [List.append_assoc]

end Discv5.ShellSend.ARM64.MacOS
