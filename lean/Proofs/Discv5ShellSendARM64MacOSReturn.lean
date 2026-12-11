import Proofs.Discv5ShellSendARM64MacOSStorage

namespace Discv5.ShellSend.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr (sockaddr)

set_option maxRecDepth 6500

def abiRegisters (s t : State) : Prop :=
  t.readReg64 (.gpr 19) = s.readReg64 (.gpr 19) ∧
  t.readReg64 (.gpr 20) = s.readReg64 (.gpr 20) ∧
  t.readReg64 (.gpr 21) = s.readReg64 (.gpr 21) ∧
  t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
  t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
  t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24) ∧
  t.readReg64 (.gpr 29) = s.readReg64 (.gpr 29) ∧
  t.readReg64 .lr = s.readReg64 .lr

def epilogueTrace (s : State) : List Observation :=
  [.ordinary ⟨sitePC s.pc 35, none, none⟩,
   .ordinary ⟨sitePC s.pc 36, some ((frame s).base + 48, 16), none⟩,
   .ordinary ⟨sitePC s.pc 37, some ((frame s).base + 32, 16), none⟩,
   .ordinary ⟨sitePC s.pc 38, some ((frame s).base + 16, 16), none⟩,
   .ordinary ⟨sitePC s.pc 39, some ((frame s).base, 16), none⟩,
   .ordinary ⟨sitePC s.pc 40, none, none⟩]

theorem restoreProperties {loader table socket act s t} (entry : Entry loader table socket act s) (env : Environment) (phase : ErrorState)
    (stable : MemoryFrame loader s t) (saved : Saved s t) (running : t.status = .Running)
    (sp : t.sp = (frame s).base) (pc : t.pc = sitePC s.pc 35) :
    Replay env loader s.pc (continuation s) phase t (epilogueTrace s) [] phase (returnState t) ∧
    (returnState t).pc = continuation s ∧ (returnState t).sp = s.sp ∧
    abiRegisters s (returnState t) ∧ (returnState t).readReg64 .x0 = 0#64 := by
  have a : t.spAligned = true := by
    apply Discv5.Bucket.ARM64.sp_aligned
    rw [sp]
    exact frame_aligned entry
  have readable (off : Nat) (member : off ∈ [0, 8, 16, 24, 32, 40, 48, 56]) :
      t.mem.canRead (t.sp + BitVec.ofNat 64 off) 8 = true := by
    rw [sp]
    apply read_permission stable (entry.read (frame s) (by simp))
    change off + 8 ≤ 192
    simp at member
    omega
  have walk := epilogue entry env phase stable running pc a readable
  rw [sp] at walk
  have p0 := stackSavedPair entry saved 0 (by decide)
  have p1 := stackSavedPair entry saved 1 (by decide)
  have p2 := stackSavedPair entry saved 2 (by decide)
  have p3 := stackSavedPair entry saved 3 (by decide)
  have s20 : t.mem.read64 (t.sp + 16#64 + 8#64) = s.readReg64 (.gpr 20) := by
    rw [sp, BitVec.add_assoc]
    exact p1.2
  have s22 : t.mem.read64 (t.sp + 32#64 + 8#64) = s.readReg64 (.gpr 22) := by
    rw [sp, BitVec.add_assoc]
    exact p2.2
  have s24 : t.mem.read64 (t.sp + 48#64 + 8#64) = s.readReg64 (.gpr 24) := by
    rw [sp, BitVec.add_assoc]
    exact p3.2
  have s19 : t.mem.read64 (t.sp + 16#64) = s.readReg64 (.gpr 19) := by rw [sp]; exact p1.1
  have s21 : t.mem.read64 (t.sp + 32#64) = s.readReg64 (.gpr 21) := by rw [sp]; exact p2.1
  have s23 : t.mem.read64 (t.sp + 48#64) = s.readReg64 (.gpr 23) := by rw [sp]; exact p3.1
  have s29 : t.mem.read64 t.sp = s.readReg64 (.gpr 29) := by
    have h := p0.1
    change t.mem.read64 ((frame s).base + 0#64) = s.readReg64 (.gpr 29) at h
    rw [BitVec.add_zero] at h
    rw [sp]
    exact h
  have linked : t.mem.read64 (t.sp + 8#64) = continuation s := by rw [sp]; exact p0.2
  have restored : (returnState t).sp = s.sp := by
    change t.sp + 192#64 = _
    rw [sp]
    exact BitVec.sub_add_cancel _ _
  exact ⟨walk, linked, restored, ⟨s19, s20, s21, s22, s23, s24, s29, linked⟩, rfl⟩

theorem nonSendBranch {loader table socket kind s} (entry : Entry loader table socket (.other kind) s) :
    (pBranch s).pc = sitePC s.pc 34 := by
  have notSend : kind.toBitVec ≠ 1#64 := by
    intro h
    exact entry.wellFormed (UInt64.toBitVec_inj.mp h)
  change (if (p15 s).readReg64 (.gpr 10) = 1#64 then _ else _) = _
  rw [kindRead entry, entry.actionEncoding, if_neg notSend]

def eventWriteTrace (s : State) : List Observation :=
  [.ordinary ⟨sitePC s.pc 34, none, some ((eventStorage s).base + 16, 8)⟩]

def callerTrace (s : State) := setupTrace s ++ preambleTrace s

theorem callerWalk {loader table socket act s} (entry : Entry loader table socket act s) (env : Environment) :
    Replay env loader s.pc (continuation s) .idle s (callerTrace s) [] .idle (pBranch s) :=
  (setup entry env).append (preamble entry env)

structure Returned (env : Environment) (loader : Loader) (s t : State) (trace : List Observation)
    (sent : List SendEffect) (event : SentEvent) : Prop where
  replay : ∃ phase, Replay env loader s.pc (continuation s) .idle s trace sent phase t
  pc : t.pc = continuation s
  sp : t.sp = s.sp
  saved : abiRegisters s t
  status : t.readReg64 .x0 = 0#64
  running : t.status = .Running
  output : encodeEvent s t event
  frame : MemoryFrame loader s t

theorem finishes {loader table socket act s t trace sent} (entry : Entry loader table socket act s)
    (env : Environment) (phase : ErrorState)
    (walk : Replay env loader s.pc (continuation s) .idle s trace sent phase t)
    (stable : MemoryFrame loader s t) (saved : Saved s t) (live : t.status = .Running)
    (sp : t.sp = (frame s).base) (pc : t.pc = sitePC s.pc 35)
    {event : SentEvent} (output : encodeEvent s t event) :
    Returned env loader s (returnState t) (trace ++ epilogueTrace s) sent event := by
  obtain ⟨restore, ret, stack, regs, code⟩ := restoreProperties entry env phase stable saved live sp pc
  exact ⟨⟨phase, by simpa only [List.append_nil] using walk.append restore⟩,
    ret, stack, regs, code, live, output, stable⟩

theorem eventWrite {loader table socket act s t} (entry : Entry loader table socket act s)
    (env : Environment) (phase : ErrorState)
    (stable : MemoryFrame loader s t) (live : t.status = .Running) (pc : t.pc = sitePC s.pc 34)
    (event : t.readReg64 (.gpr 21) = (eventStorage s).base) (error : Address)
    (errorRegister : t.readReg64 (.gpr 9) = error) :
    Replay env loader s.pc (continuation s) phase t (eventWriteTrace s) [] phase
      (eventAt s 35 16 error t) := by
  have writable := write_permission stable (entry.write (eventStorage s) (by simp))
    (off := 16) (width := 8) (by change 24 ≤ 24; decide)
  have instruction : (program s.pc).evalInst instructions[34]! t = eventAt s 35 16 error t := by
    change (if !(t.mem.canWrite (t.readReg64 (.gpr 21) + 16#64) 8) then _ else _) = _
    rw [event, writable]
    change Discv5.ShellSockaddr.ARM64.memoryAt t
      (t.mem.write64 ((eventStorage s).base + 16#64) (t.readReg64 (.gpr 9))) (t.pc + 4#64) = _
    rw [pc, show sitePC s.pc 34 + 4#64 = sitePC s.pc 35 from
      Discv5.ShellSockaddr.ARM64.site_advance _ _, errorRegister]
    rfl
  have walk := retire entry env phase ⟨34, by decide⟩ stable live pc instruction
  change Replay env loader s.pc (continuation s) phase t
    [.ordinary ⟨t.pc, none, some (t.readReg64 (.gpr 21) + 16#64, 8)⟩] [] phase _ at walk
  rw [pc, event] at walk
  exact walk

theorem finishesError {loader table socket act s t trace sent} (entry : Entry loader table socket act s)
    (env : Environment) (phase : ErrorState)
    (walk : Replay env loader s.pc (continuation s) .idle s trace sent phase t)
    (stable : MemoryFrame loader s t) (saved : Saved s t) (live : t.status = .Running)
    (sp : t.sp = (frame s).base) (pc : t.pc = sitePC s.pc 34)
    (eventReg : t.readReg64 (.gpr 21) = (eventStorage s).base)
    (error : UInt64) (errorReg : t.readReg64 (.gpr 9) = error.toBitVec)
    (prepared : encodeEvent s t {}) :
    Returned env loader s (returnState (eventAt s 35 16 error.toBitVec t))
      ((trace ++ eventWriteTrace s) ++ epilogueTrace s) sent {error := error} := by
  have write := eventWrite entry env phase stable live pc eventReg error.toBitVec errorReg
  have next := walk.append write
  rw [List.append_nil] at next
  exact finishes entry env phase next (eventFrame entry stable 35 16 error.toBitVec (by decide))
    (eventSaved entry saved 35 16 error.toBitVec (by decide)) live sp rfl (writtenEvent entry prepared error)

def canonicalChild (s : State) := Discv5.ShellSockaddr.ARM64.MacOS.nativeTrace (atChild s)

def kindRejectedTrace (s : State) : List Observation :=
  callerTrace s ++ eventWriteTrace s ++ epilogueTrace s

def familyRejectedTrace (s : State) : List Observation :=
  ((((callerTrace s ++ childCallTrace s) ++ (canonicalChild s).map Observation.child) ++ familyCheckTrace s) ++
    eventWriteTrace s) ++ epilogueTrace s

theorem rejectsKind {loader table socket s kind} (entry : Entry loader table socket (.other kind) s)
    (env : Environment) :
    ∃ t trace, Returned env loader s t trace [] {error := 22} ∧ trace.length ≤ 24 ∧ trace = kindRejectedTrace s := by
  refine ⟨_, _, finishesError entry env .idle (callerWalk entry env) (preambleFrame entry)
    (preambleSaved entry) entry.running rfl (nonSendBranch entry) rfl 22 rfl (preambleEvent entry), ?_, rfl⟩
  change 24 ≤ 24
  decide

theorem rejectsFamily {loader table socket dest payload s} (entry : Entry loader table socket (.send dest payload) s)
    (env : Environment) (empty : (sockaddr .macos socket.family dest).length = 0) :
    ∃ t trace, Returned env loader s t trace [] {error := 47} ∧ trace.length ≤ 54 ∧ trace = familyRejectedTrace s := by
  obtain ⟨childTrace, child, done, childWalk, bound⟩ := childContinuation entry env
  have vals := childValues entry done
  have stable := afterChildFrame entry done
  have zero : child.readReg64 .x0 = 0#64 := by rw [(childDestination entry done).1, empty]
  have branch : (bBranch s child).pc = sitePC s.pc 34 := by simp [bBranch, State.setPC, zero]
  have walk := (((callerWalk entry env).append (walkToChild entry env)).append childWalk).append
    (familyCheck entry env vals stable)
  have returned := finishesError entry env .idle walk stable (afterChildSaved (t := child) entry done) vals.live
    vals.sp branch vals.event 47 rfl (show encodeEvent s (bBranch s child) {} from childEvent (t := child) entry done)
  have canonical := (Discv5.ShellSockaddr.ARM64.MacOS.complete (childEntry entry) done).traceEq
  refine ⟨_, _, returned, ?_, ?_⟩
  · simp [callerTrace, setupTrace, saveTrace, preambleTrace, childCallTrace, familyCheckTrace, eventWriteTrace,
    epilogueTrace]
    omega
  · simp only [familyRejectedTrace, canonicalChild, canonical]

end Discv5.ShellSend.ARM64.MacOS
