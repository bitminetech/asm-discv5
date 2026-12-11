import Proofs.Discv5ShellSendARM64WindowsStorage
import Proofs.Discv5ShellSendARM64WindowsABI

namespace Discv5.ShellSend.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (slot saveOrder)
open Discv5.ShellSockaddr (UDPEndpoint sockaddr)

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def restoreTrace (s : State) : List Observation :=
  [.ordinary ⟨sitePC s.pc 38, some (savesBase s + 48, 16), none⟩,
   .ordinary ⟨sitePC s.pc 39, some (savesBase s + 32, 16), none⟩,
   .ordinary ⟨sitePC s.pc 40, some (savesBase s + 16, 16), none⟩,
   .ordinary ⟨sitePC s.pc 41, some (savesBase s, 16), none⟩,
   .ordinary ⟨sitePC s.pc 42, none, none⟩]

theorem restoreProperties {sendAPI errorAPI table socket act s t} (entry : Entry sendAPI errorAPI table socket act s) (env : Environment) (phase : ErrorState)
    (stable : MemoryFrame s t) (saved : Saved s t) (running : t.status = .Running)
    (sp : t.sp = savesBase s) (pc : t.pc = sitePC s.pc 38) :
    Replay env s.pc (continuation s) sendAPI errorAPI phase t (restoreTrace s) [] phase (returnState t) ∧
    (returnState t).pc = continuation s ∧ (returnState t).sp = s.sp ∧
    abiRegisters s (returnState t) := by
  have a : t.spAligned = true := by
    apply Discv5.Bucket.ARM64.sp_aligned
    rw [sp]
    exact frame_aligned entry
  have readable (off : Nat) (member : off ∈ [0, 8, 16, 24, 32, 40, 48, 56]) :
      t.mem.canRead (t.sp + BitVec.ofNat 64 off) 8 = true := by
    rw [sp, savesBase_eq, BitVec.add_assoc, ← show BitVec.ofNat 64 128 = 128#64 from rfl,
      ← BitVec.ofNat_add]
    apply read_permission stable (entry.read (frame s) (by simp))
    change 128 + off + 8 ≤ 192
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
    change t.mem.read64 (savesBase s + 0#64) = s.readReg64 (.gpr 29) at h
    rw [BitVec.add_zero] at h
    rw [sp]
    exact h
  have linked : t.mem.read64 (t.sp + 8#64) = continuation s := by rw [sp]; exact p0.2
  have restored : (returnState t).sp = s.sp := by
    change t.sp + 64#64 = _
    rw [sp]
    exact BitVec.sub_add_cancel _ _
  exact ⟨walk, linked, restored, ⟨s19, s20, s21, s22, s23, s24, s29, linked⟩⟩

theorem nonSendBranch {sendAPI errorAPI table socket kind s} (entry : Entry sendAPI errorAPI table socket (.other kind) s) :
    (pBranch s).pc = sitePC s.pc 35 := by
  have notSend : kind.toBitVec ≠ 1#64 := by
    intro h
    exact entry.wellFormed (UInt64.toBitVec_inj.mp h)
  change (if (p15 s).readReg64 (.gpr 10) = 1#64 then _ else _) = _
  rw [kindRead entry, entry.actionEncoding, if_neg notSend]

def eventWriteTrace (s : State) : List Observation :=
  [.ordinary ⟨sitePC s.pc 35, none, some ((eventStorage s).base + 16, 8)⟩]

def reserveTrace (s : State) : List Observation := [.ordinary ⟨sitePC s.pc 5, none, none⟩]

def callerTrace (s : State) := (setupTrace s ++ reserveTrace s) ++ preambleTrace s

def epilogueTrace (s : State) : List Observation :=
  [.ordinary ⟨sitePC s.pc 36, none, none⟩, .ordinary ⟨sitePC s.pc 37, none, none⟩] ++ restoreTrace s

theorem callerWalk {sendAPI errorAPI table socket act s} (entry : Entry sendAPI errorAPI table socket act s) (env : Environment) :
    Replay env s.pc (continuation s) sendAPI errorAPI .idle s (callerTrace s) [] .idle (pBranch s) :=
  ((setup entry env).append (reserve entry env)).append (preamble entry env)

structure Outcome (s t : State) (sendAPI errorAPI : Address) (env : Environment)
    (phase : ErrorState) (trace : List Observation)
    (sent : List SendEffect) (event : SentEvent) : Prop where
  walk : Replay env s.pc (continuation s) sendAPI errorAPI .idle s trace sent phase t
  returned : t.pc = continuation s
  memory : MemoryFrame s t
  registers : abiRegisters s t
  stack : t.sp = s.sp
  status : t.readReg64 .x0 = 0#64
  live : t.status = .Running
  ambient : Ambient s t
  output : encodeEvent s t event

def finishedState (t : State) : State := returnState (releaseLocal t)

theorem finishOutcome {sendAPI errorAPI table socket act s t trace sent phase}
    (entry : Entry sendAPI errorAPI table socket act s)
    (env : Environment) (event : SentEvent)
    (walk : Replay env s.pc (continuation s) sendAPI errorAPI .idle s trace sent phase t)
    (stable : MemoryFrame s t) (saved : Saved s t) (running : t.status = .Running)
    (sp : t.sp = (frame s).base) (pc : t.pc = sitePC s.pc 36) (ambient : Ambient s t)
    (output : encodeEvent s t event) :
    Outcome s (finishedState t) sendAPI errorAPI env phase (trace ++ epilogueTrace s) sent event := by
  let u := releaseLocal t
  have nextPC : u.pc = sitePC s.pc 38 := by
    change t.pc + 4#64 + 4#64 = _
    rw [pc, show sitePC s.pc 36 + 4#64 = sitePC s.pc 37 from Discv5.ShellSockaddr.ARM64.site_advance _ _,
      show sitePC s.pc 37 + 4#64 = sitePC s.pc 38 from Discv5.ShellSockaddr.ARM64.site_advance _ _]
  have nextSP : u.sp = savesBase s := by
    change t.sp + 128#64 = _
    rw [sp, savesBase_eq]
  have start := release entry env phase stable running pc
  obtain ⟨leave, stop, stack, callee⟩ := restoreProperties (t := u) entry env phase
    stable saved running nextSP nextPC
  have full := walk.append (start.append leave)
  simp only [List.append_nil] at full
  exact ⟨full, stop, stable, callee, stack, rfl, running,
    ambient.transfer ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩, output⟩

theorem writeStatus {sendAPI errorAPI table socket act s t}
    (entry : Entry sendAPI errorAPI table socket act s) (env : Environment) (phase : ErrorState)
    (stable : MemoryFrame s t) (live : t.status = .Running) (pc : t.pc = sitePC s.pc 35)
    (destination : t.readReg64 (.gpr 21) = (eventStorage s).base)
    (error : UInt64) (value : t.readReg64 (.gpr 23) = error.toBitVec) :
    Replay env s.pc (continuation s) sendAPI errorAPI phase t (eventWriteTrace s) [] phase
      (eventAt s 36 16 error.toBitVec t) := by
  have run := retireEvent entry env phase stable ⟨35, by decide⟩ (.gpr 23) 16
    (by decide) live pc rfl destination
  rw [pc, value] at run
  exact run

theorem nonSendOutcome {sendAPI errorAPI table socket kind s} (entry : Entry sendAPI errorAPI table socket (.other kind) s)
    (env : Environment) :
    Outcome s (finishedState (eventAt s 36 16 10022 (pBranch s))) sendAPI errorAPI env .idle
      ((callerTrace s ++ eventWriteTrace s) ++ epilogueTrace s) [] {error := 10022} := by
  have stored : Replay env s.pc (continuation s) sendAPI errorAPI .idle (pBranch s) (eventWriteTrace s) [] .idle
      (eventAt s 36 16 10022 (pBranch s)) :=
    writeStatus entry env .idle (preambleFrame entry) entry.running (nonSendBranch entry) rfl 10022 rfl
  exact finishOutcome (t := eventAt s 36 16 10022 (pBranch s)) entry env _ ((callerWalk entry env).append stored)
    (eventFrame entry (preambleFrame entry) 36 16 10022 (by decide))
    (eventSaved entry (preambleSaved entry) 36 16 10022 (by decide))
    entry.running rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩ (writtenEvent entry (preambleEvent entry) 10022)


abbrev ChildDone (s : State) (events : List Discv5.ShellSockaddr.ARM64.Observation) (t : State) :=
  Discv5.ShellSockaddr.ARM64.Completed .windows (childBase s.pc) (childReturn s.pc) (atChild s) events t

theorem childAmbient {sendAPI errorAPI table socket dest payload s t events}
    (entry : Entry sendAPI errorAPI table socket (.send dest payload) s) (done : ChildDone s events t) : Ambient s t := by
  have childFrame :=  ARM64.Windows.discv5_shell_sockaddr.equal.effects _ _ _ (childEntry entry) done
  have abi := ARM64.Windows.discv5_shell_sockaddr.equal.abi _ _ _ (childEntry entry) done
  unfold Discv5.ShellSockaddr.ARM64.EnvironmentalFrame at childFrame
  have normalized := congrArg ambientState childFrame
  have ambient : ambientState t = ambientState s := normalized
  refine ⟨ambient, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first
    | exact abi.2.2.2 18 (by decide) (by decide) (by decide) (by decide) (by decide)
    | exact abi.2.2.2 25 (by decide) (by decide) (by decide) (by decide) (by decide)
    | exact abi.2.2.2 26 (by decide) (by decide) (by decide) (by decide) (by decide)
    | exact abi.2.2.2 27 (by decide) (by decide) (by decide) (by decide) (by decide)
    | exact abi.2.2.2 28 (by decide) (by decide) (by decide) (by decide) (by decide)
    | intro i _ _
      have h := congrArg (fun u : State => (u.vregs.read i).truncate 64) childFrame
      exact h

def throughChild (s : State) (events : List Discv5.ShellSockaddr.ARM64.Observation) : List Observation :=
  ((callerTrace s ++ childCallTrace s) ++ events.map Observation.child) ++ familyCheckTrace s

theorem childWalk {sendAPI errorAPI table socket dest payload s t events} (entry : Entry sendAPI errorAPI table socket (.send dest payload) s)
    (env : Environment) (done : ChildDone s events t) :
    Replay env s.pc (continuation s) sendAPI errorAPI .idle s (throughChild s events) [] .idle (bBranch s t) := by
  have away : (atChild s).pc ≠ continuation s := by
    intro h
    apply entry.returnOutside.2
    rw [← h]
    have ok := Discv5.Bucket.ARM64.offset_in entry.childCodeValid (i := 0)
      (by change 0 < 148; decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at ok
    exact ok
  have go : Replay env s.pc (continuation s) sendAPI errorAPI .idle (atChild s) (events.map Observation.child) [] .idle t := by
    simpa only [List.append_nil] using (Replay.child (env := env) rfl away done (.done .idle t))
  exact (((callerWalk entry env).append (walkToChild entry env)).append go).append
    (familyCheck entry env (childValues entry done) (afterChildFrame entry done))

theorem familyRejectOutcome {sendAPI errorAPI table socket dest payload s t events}
    (entry : Entry sendAPI errorAPI table socket (.send dest payload) s) (env : Environment) (done : ChildDone s events t)
    (empty : (sockaddr .windows socket.family dest).length = 0) :
    Outcome s (finishedState (eventAt s 36 16 10047 (bBranch s t))) sendAPI errorAPI env .idle
      ((throughChild s events ++ eventWriteTrace s) ++ epilogueTrace s) [] {error := 10047} := by
  have status := (childDestination entry done).1
  rw [empty] at status
  have at35 : (bBranch s t).pc = sitePC s.pc 35 := by
    change (if t.readReg64 .x0 = 0#64 then _ else _) = _
    rw [if_pos (show t.readReg64 .x0 = 0#64 from status)]
  have v := childValues entry done
  have stable := afterChildFrame entry done
  have saved := afterChildSaved entry done
  have store : Replay env s.pc (continuation s) sendAPI errorAPI .idle (bBranch s t) (eventWriteTrace s) [] .idle
      (eventAt s 36 16 10047 (bBranch s t)) :=
    writeStatus (t := bBranch s t) entry env .idle stable v.live at35 v.event 10047 rfl
  exact finishOutcome (t := eventAt s 36 16 10047 (bBranch s t)) entry env _ ((childWalk entry env done).append store)
    (eventFrame entry stable 36 16 10047 (by decide)) (eventSaved entry saved 36 16 10047 (by decide))
    v.live v.sp rfl ((childAmbient entry (t := t) done).transfer ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩) (writtenEvent entry (childEvent entry (t := t) done) 10047)

end Discv5.ShellSend.ARM64.Windows
