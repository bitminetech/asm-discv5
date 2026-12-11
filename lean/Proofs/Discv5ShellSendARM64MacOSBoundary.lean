import Proofs.Discv5ShellSendARM64MacOSCall

namespace Discv5.ShellSend.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr (sockaddr)

set_option maxRecDepth 6500
set_option maxHeartbeats 4500000

def sendBoundary (loader : Loader) (env : Environment) (s child : State) : State :=
  importState loader env s .sendto (atImport s .sendto (b29 s child))

theorem boundaryArguments (loader : Loader) (env : Environment) (s child : State) :
    arguments (sendBoundary loader env s child) = arguments (b29 s child) := by
  have preserved (i : BitVec 5) (fit : i.toNat ≤ 8) :
      (sendBoundary loader env s child).regs.read i = (b29 s child).regs.read i :=
    (importRegs s _ env loader .sendto i (.inl fit)).trans (by
      simp [atImport, State.writeReg64, State.setPC, RegFile.read, RegFile.write]
      intro eq
      subst i
      simp at fit)
  have x0 := preserved 0#5 (by decide)
  have x1 := preserved 1#5 (by decide)
  have x2 := preserved 2#5 (by decide)
  have x3 := preserved 3 (by decide)
  have x4 := preserved 4 (by decide)
  have x5 := preserved 5 (by decide)
  simp only [arguments, State.readReg64, x0, x1, x2, x3, x4, x5]

theorem boundaryPermissions {loader table socket dest payload s child}
    (entry : Entry loader table socket (.send dest payload) s) (env : Environment)
    (stable : MemoryFrame loader s (sendBoundary loader env s child))
    (length : child.readReg64 .x0 = BitVec.ofNat 64 (sockaddr .macos socket.family dest).length)
    (childStable : MemoryFrame loader s child) :
    (arguments (sendBoundary loader env s child)).Permitted (sendBoundary loader env s child).mem := by
  let layout := sockaddr .macos socket.family dest
  have size : layout.length ≤ 32 := layoutBound socket dest
  have payloadGrant := read_permission stable
    (entry.read (actionStorage s (.send dest payload)) (by simp))
    (off := 56) (width := payload.length) (by simp [actionStorage])
  have destGrant := read_permission stable
    (entry.read (frame s) (by simp)) (off := 64) (width := layout.length)
    (by change 64 + layout.length ≤ 192; omega)
  rw [boundaryArguments, boundArguments entry childStable length]
  refine ⟨rfl, ?_, ?_⟩
  · change (sendBoundary loader env s child).mem.canRead (s.readReg64 .x1 + 56)
      (BitVec.ofNat 64 payload.length).toNat = true
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show payload.length < 2^64 from by
      have h := entry.wellFormed.2
      omega)]
    exact payloadGrant
  · change (sendBoundary loader env s child).mem.canRead (sockaddrAddress s)
      (BitVec.ofNat 32 layout.length).toNat = true
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show layout.length < 2^32 from by omega)]
    exact destGrant

theorem sendBoundaryTrace {loader table socket dest payload s child childTrace}
    (entry : Entry loader table socket (.send dest payload) s) (env : Environment)
    (done : Discv5.ShellSockaddr.ARM64.Completed .macos (childBase s.pc) (childReturn s.pc)
      (atChild s) childTrace child) (nonempty : child.readReg64 .x0 ≠ 0#64) :
    Replay env loader s.pc (continuation s) .idle child
      (familyCheckTrace s ++ sendSetupTrace s ++
        [.ordinary ⟨sitePC s.pc 29, none, none⟩] ++ importTrace loader s .sendto) []
      .idle (sendBoundary loader env s child) ∧
    MemoryFrame loader s (sendBoundary loader env s child) ∧
    (sendBoundary loader env s child).sp = (frame s).base := by
  have stable := afterChildFrame entry done
  have values := childValues entry done
  have ready : MemoryFrame loader s (b29 s child) := stable
  have toStub := callerBL entry env .idle .sendto ready rfl values.live
  have stubFrame : MemoryFrame loader s (atImport s .sendto (b29 s child)) := stable
  have stub := executeImport entry env .idle .sendto stubFrame rfl values.live values.sp
    (by simp [atImport, State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]) (initialSlot entry done .sendto)
  refine ⟨?_, importFrame entry env .sendto stubFrame, importSP _ _ _ _ _ values.sp⟩
  exact (((familyCheck entry env values stable).append (sendSetup entry env values stable nonempty)).append
    toStub).append stub

/-- At the Darwin cancellation handoff the syscall has released both read
loans. The thread's runtime continuation is external to the shell, including
cleanup callbacks, their effects and stack reclamation. -/
inductive Cancellation where
  | beforeSyscall
  | interruptedSyscall
  deriving DecidableEq

structure CancellationHandoff where
  operation : SendCall
  timing : Cancellation
  unavailableOutput : Region
  abandonedFrame : Region

def cancelHandoff (s t : State) (timing : Cancellation) : CancellationHandoff :=
  ⟨arguments t, timing, eventStorage s, frame s⟩

def boundaryTrace (loader : Loader) (s : State)
    (childTrace : List Discv5.ShellSockaddr.ARM64.Observation) : List Observation :=
  setupTrace s ++ preambleTrace s ++ childCallTrace s ++ childTrace.map Observation.child ++
    (familyCheckTrace s ++ sendSetupTrace s ++
      [.ordinary ⟨sitePC s.pc 29, none, none⟩] ++ importTrace loader s .sendto)

theorem reachesSendBoundary {loader table socket dest payload s}
    (entry : Entry loader table socket (.send dest payload) s) (env : Environment)
    (nonempty : (sockaddr .macos socket.family dest).length ≠ 0) :
    ∃ trace t,
      Replay env loader s.pc (continuation s) .idle s trace [] .idle t ∧
      trace.length ≤ 66 ∧ t.pc = loader.api .sendto ∧
      t.sp = (frame s).base ∧ t.status = .Running ∧
      (arguments t).Permitted t.mem ∧
      arguments t = nativeCall socket s payload.length (sockaddr .macos socket.family dest).length ∧
      MemoryFrame loader s t := by
  obtain ⟨childTrace, child, done, childRun, childBound⟩ := childContinuation entry env
  have layout := childDestination entry done
  have nativeNonempty : child.readReg64 .x0 ≠ 0#64 := by
    rw [layout.1]
    intro zero
    apply nonempty
    have h := congrArg BitVec.toNat zero
    have bound := layoutBound socket dest
    simpa [Nat.mod_eq_of_lt (show (sockaddr .macos socket.family dest).length < 2^64 from by omega)] using h
  obtain ⟨boundaryRun, stable, sp⟩ := sendBoundaryTrace entry env done nativeNonempty
  have run := ((((setup entry env).append (preamble entry env)).append
    (walkToChild entry env)).append childRun).append boundaryRun
  refine ⟨boundaryTrace loader s childTrace, sendBoundary loader env s child, run, ?_,
    importPC _ _ _ _ _, sp, (importLive _ _ _ _ _).trans (childValues entry done).live,
    boundaryPermissions entry env stable layout.1 (afterChildFrame entry done), ?_, stable⟩
  · unfold boundaryTrace importTrace
    cases loader.binding .sendto <;>
      simp [setupTrace, preambleTrace, childCallTrace, familyCheckTrace, sendSetupTrace,
        saveTrace, stubTrace, helperTrace, commonTrace] <;> omega
  · exact (boundaryArguments _ _ _ _).trans (boundArguments entry (afterChildFrame entry done) layout.1)

/-- This result type has no shell continuation, normal status, event
publication, or outstanding native memory borrow. A runtime cleanup callback
can use resources it already owns after this handoff. -/
inductive Cancelled (env : Environment) (loader : Loader) (s : State) :
    List Observation → CancellationHandoff → Prop where
  | handoff {trace t} (timing : Cancellation) :
      Replay env loader s.pc (continuation s) .idle s trace [] .idle t →
      t.pc = loader.api .sendto →
      (arguments t).Permitted t.mem →
      Cancelled env loader s (trace ++ [.send t.pc (arguments t)]) (cancelHandoff s t timing)

theorem cancellableSend {loader table socket dest payload s}
    (entry : Entry loader table socket (.send dest payload) s) (env : Environment)
    (nonempty : (sockaddr .macos socket.family dest).length ≠ 0) (timing : Cancellation) :
    ∃ trace handoff,
      Cancelled env loader s trace handoff ∧ trace.length ≤ 67 ∧
      handoff.operation = nativeCall socket s payload.length (sockaddr .macos socket.family dest).length ∧
      handoff.timing = timing ∧ handoff.unavailableOutput = eventStorage s ∧
      handoff.abandonedFrame = frame s ∧ Owns table socket := by
  obtain ⟨trace, t, run, bound, pc, _, _, permission, request, _⟩ :=
    reachesSendBoundary entry env nonempty
  exact ⟨_, _, .handoff timing run pc permission, by simp; omega, request,
    rfl, rfl, rfl, entry.owns⟩

end Discv5.ShellSend.ARM64.MacOS
