import Proofs.Discv5ShellSendARM64MacOSReturn

namespace Discv5.ShellSend.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr (sockaddr)
open Discv5.Bucket.ARM64 (offset_in)
open Discv5.ENREndpoint.ARM64 (read64_same)

set_option maxRecDepth 6500
set_option maxHeartbeats 5000000

private theorem stubLink (base target : Address) (name : Import) (u : State) :
    (afterStub base name target u).readReg64 .lr = u.readReg64 .lr := rfl

private theorem boundReturnLink (base : Address) (loader : Loader) (env : Environment)
    (name : Import) (u : State) :
    (boundReturn base loader env name u).readReg64 .lr = u.readReg64 .lr := by
  simp [boundReturn, State.readReg64, RegFile.read]

private theorem boundLink (loader : Loader) (env : Environment) (s u : State) (name : Import) :
    (boundState loader env s name u).readReg64 .lr = u.readReg64 .lr :=
  (boundReturnLink s.pc loader env name (atBinder loader s (sharedHelper s.pc name u))).trans
    (binderLR loader s u name)

theorem importLink (loader : Loader) (env : Environment) (s u : State) (name : Import) :
    (importState loader env s name u).readReg64 .lr = u.readReg64 .lr := by
  unfold importState
  cases loader.binding name
  · exact (boundLink loader env s _ name).trans (stubLink _ _ name u)
  · exact stubLink _ _ name u

structure SendBoundary (loader : Loader) (env : Environment) (socket : Socket)
    (dest : Discv5.ShellSockaddr.UDPEndpoint) (payload : List UInt8) (s t : State)
    (trace : List Observation) : Prop where
  walk : Replay env loader s.pc (continuation s) .idle s trace [] .idle t
  bound : trace.length ≤ 66
  canonical : trace = boundaryTrace loader s (canonicalChild s)
  target : t.pc = loader.api .sendto
  link : t.readReg64 .lr = lazyResume s.pc .sendto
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
  errnoSlot : t.mem.read64 (lazySlot s.pc .errno) = importTarget loader s.pc .errno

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
  have eventReg : t.readReg64 (.gpr 21) = (eventStorage s).base := by
    change t.regs.read 21 = _
    rw [show t.regs.read 21 = (atImport s .sendto (b29 s child)).regs.read 21 from
      importRegs s _ env loader .sendto 21 (.inr (by decide))]
    simpa [atImport, b29, b28, b27, b26, b25, b24, bBranch, b22, regAt,
      State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write] using childRegs.event
  have retained : Saved s (atImport s .sendto (b29 s child)) := afterChildSaved (t := child) entry childDone
  have preEvent : encodeEvent s (atImport s .sendto (b29 s child)) {} := childEvent (t := child) entry childDone
  refine ⟨t, boundaryTrace loader s childTrace, run, ?_, ?_, importPC _ _ _ _ _,
    (importLink _ _ _ _ _).trans (by simp [atImport, State.setPC, State.writeReg64,
      State.readReg64, RegFile.read, RegFile.write]),
    sp, importSaved entry env .sendto retained, eventReg,
    (importLive _ _ _ _ _).trans childRegs.live, importEvent entry env .sendto preEvent,
    stable, args, boundaryPermissions entry env stable len childFrame, ?_, ?_, ?_⟩
  · unfold boundaryTrace importTrace
    cases loader.binding .sendto <;>
      simp [setupTrace, preambleTrace, childCallTrace, familyCheckTrace, sendSetupTrace,
        saveTrace, stubTrace, helperTrace, commonTrace] <;> omega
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
    refine Eq.trans ?_ (destinationBytes entry childDone)
    apply List.map_congr_left
    intro i hit
    have inside := offset_span (entry.validData (frame s) (by simp)) (off := 64)
      (width := layout.length) (by change 64 + layout.length ≤ 192; omega) i (List.mem_range.mp hit)
    have eq := writableDuringImport entry env .sendto (.inl inside)
      (u := atImport s .sendto (b29 s child))
    simp only [Memory.read8]
    rw [show t.mem.cells (sockaddrAddress s + BitVec.ofNat 64 i) =
      child.mem.cells (sockaddrAddress s + BitVec.ofNat 64 i) from eq]
  · rw [← initialSlot entry childDone .errno]
    apply read64_same
    intro i hi
    have slotErr := slotMember s .errno
    have slotSend := slotMember s .sendto
    have slotStable := entry.valid _ (List.mem_append_left _ (List.mem_append_right _ slotErr))
    have inside := offset_in slotStable hi
    have helperApart := entry.disjointWrites (helperStack s) (by simp) (Region.mk (lazySlot s.pc .errno) 8)
      (List.mem_append_left _ (List.mem_append_right _ slotErr))
    have two : (Region.mk (lazySlot s.pc .sendto) 8).Disjoint (Region.mk (lazySlot s.pc .errno) 8) := by
      have slots := entry.disjointLoader
      rw [List.pairwise_append, loaderData] at slots
      exact (List.pairwise_cons.mp slots.2.1).1 _ (by simp)
    exact importDataOutside entry env .sendto (fun h => helperApart _ inside h)
      (fun h => two _ h inside)

end Discv5.ShellSend.ARM64.MacOS
