import Proofs.Discv5ShellSendARM64MacOSReturn

namespace Discv5.ShellSend.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr (sockaddr)
open Discv5.Bucket.ARM64 (offset_in)
open Discv5.ENREndpoint.ARM64 (read64_same)

set_option maxRecDepth 6500
set_option maxHeartbeats 5000000

theorem importLink (loader : Loader) (env : Environment) (s u : State) (name : Import) :
    (importState loader env s name u).readReg64 .lr = u.readReg64 .lr := rfl

structure SendBoundary (loader : Loader) (env : Environment) (socket : Socket)
    (dest : Discv5.ShellSockaddr.UDPEndpoint) (payload : List UInt8) (s t : State)
    (trace : List Observation) : Prop where
  walk : Replay env loader s.pc (continuation s) .idle s trace [] .idle t
  bound : trace.length ≤ 66
  canonical : trace = boundaryTrace loader s (canonicalChild s)
  target : t.pc = loader.api .sendto
  link : t.readReg64 .lr = importResume s.pc .sendto
  stack : t.sp = (frame s).base
  saved : Saved s t
  eventReg : t.readReg64 (.gpr 21) = (eventStorage s).base
  live : t.status = .Running
  initializedEvent : encodeEvent s t {}
  frame : MemoryFrame loader s t
  args : arguments t = nativeCall socket s payload.length (sockaddr .macos socket.family dest).length
  grants : (arguments t).Permitted t.mem
  payloadBytes : readBytes t.mem (arguments t).payloadAddress (arguments t).payloadLength.toNat = payload
  destinationBytes : readBytes t.mem (arguments t).destinationAddress (arguments t).destinationLength.toNat =
    let layout := sockaddr .macos socket.family dest
    (List.range layout.length).map layout.byte
  errnoSlot : t.mem.read64 (gotSlot s.pc .errno) = importTarget loader s.pc .errno

private theorem boundaryEventRegister (loader : Loader) (env : Environment) (s child : State) :
    (sendBoundary loader env s child).readReg64 (.gpr 21) = child.readReg64 (.gpr 21) := rfl

private theorem boundaryMemory (loader : Loader) (env : Environment) (s child : State) :
    (sendBoundary loader env s child).mem = child.mem := rfl

private theorem boundaryLink (loader : Loader) (env : Environment) (s child : State) :
    (sendBoundary loader env s child).readReg64 .lr = importResume s.pc .sendto := by
  unfold sendBoundary
  rw [importLink]
  simp [atImport, State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]

theorem boundary {loader table socket dest payload s}
    (entry : Entry loader table socket (.send dest payload) s) (env : Environment)
    (nonempty : (sockaddr .macos socket.family dest).length ≠ 0) :
    ∃ t trace, SendBoundary loader env socket dest payload s t trace := by
  let layout := sockaddr .macos socket.family dest
  obtain ⟨childTrace, child, childDone, childRun, childBound⟩ := childContinuation entry env
  have len : child.readReg64 .x0 = BitVec.ofNat 64 layout.length :=
    (childDestination entry childDone).1
  have layoutBound : layout.length ≤ 32 := layoutBound socket dest
  have nonzero : child.readReg64 .x0 ≠ 0#64 := by
    rw [len]
    intro zero
    apply nonempty
    have h := congrArg BitVec.toNat zero
    simpa [Nat.mod_eq_of_lt (show layout.length < 2^64 by omega)] using h
  have childFrame := afterChildFrame entry childDone
  have childRegs := childValues entry childDone
  obtain ⟨callRun, stable, sp⟩ := sendBoundaryTrace entry env childDone nonzero
  let t := sendBoundary loader env s child
  have run := ((((setup entry env).append (preamble entry env)).append
    (walkToChild entry env)).append childRun).append callRun
  have args := (boundaryArguments loader env s child).trans (boundArguments entry childFrame len)
  have eventReg : t.readReg64 (.gpr 21) = (eventStorage s).base :=
    (boundaryEventRegister loader env s child).trans childRegs.event
  have retained : Saved s (atImport s .sendto (b29 s child)) := afterChildSaved (t := child) entry childDone
  have preEvent : encodeEvent s (atImport s .sendto (b29 s child)) {} := childEvent (t := child) entry childDone
  refine ⟨t, boundaryTrace loader s childTrace, run, ?_, ?_, importPC _ _ _ _ _,
    boundaryLink loader env s child,
    sp, importSaved entry env .sendto retained, eventReg,
    (importLive _ _ _ _ _).trans childRegs.live, importEvent entry env .sendto preEvent,
    stable, args, boundaryPermissions entry env stable len childFrame, ?_, ?_, ?_⟩
  · simp [boundaryTrace, importTrace, setupTrace, preambleTrace, childCallTrace, familyCheckTrace,
      sendSetupTrace, saveTrace, stubTrace]
    omega
  · have canonical := (Discv5.ShellSockaddr.ARM64.MacOS.complete (childEntry entry) childDone).traceEq
    rw [canonical]
    rfl
  · rw [args]
    change readBytes t.mem (s.readReg64 .x1 + 56#64) (BitVec.ofNat 64 payload.length).toNat = payload
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show payload.length < 2^64 by
      have h := entry.wellFormed.2
      omega)]
    exact payloadStable entry stable
  · rw [args]
    change readBytes t.mem (sockaddrAddress s) (BitVec.ofNat 32 layout.length).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show layout.length < 2^32 by omega)]
    rw [boundaryMemory loader env s child]
    exact destinationBytes entry childDone
  · exact initialSlot entry childDone .errno

end Discv5.ShellSend.ARM64.MacOS
