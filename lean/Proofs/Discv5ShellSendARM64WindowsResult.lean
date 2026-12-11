import Proofs.Discv5ShellSendARM64WindowsRun

namespace Discv5.ShellSend.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr (UDPEndpoint sockaddr)
open Discv5.ShellSockaddr.ARM64 (site_advance)

set_option maxRecDepth 6000
set_option maxHeartbeats 900000

def callTrace (s : State) (sendAPI : Address) (call : SendCall) : List Observation :=
  [.ordinary ⟨sitePC s.pc 30, none, none⟩] ++ thunkTrace s.pc .sendto ++ [.send sendAPI call]

def errorTrace (s : State) (errorAPI : Address) : List Observation :=
  [.ordinary ⟨sitePC s.pc 33, none, none⟩] ++ thunkTrace s.pc .getError ++
    [.getError errorAPI, .ordinary ⟨sitePC s.pc 34, none, none⟩]

def effect (socket : Socket) (dest : UDPEndpoint) (payload : List UInt8) (s : State)
    (c : Completion) : SendEffect :=
  let layout := sockaddr .windows socket.family dest
  ⟨nativeCall socket s payload.length layout.length, payload, (List.range layout.length).map layout.byte, c⟩

def issueTrace (s : State) (sendAPI : Address) (events : List Discv5.ShellSockaddr.ARM64.Observation)
    (call : SendCall) : List Observation :=
  (throughChild s events ++ sendSetupTrace s) ++ callTrace s sendAPI call

theorem issueWalk {sendAPI errorAPI table socket dest payload s t events}
    (entry : Entry sendAPI errorAPI table socket (.send dest payload) s) (env : Environment)
    (done : ChildDone s events t) (present : (sockaddr .windows socket.family dest).length ≠ 0) :
    let sent := effect socket dest payload s env.completion
    Replay env s.pc (continuation s) sendAPI errorAPI .idle s (issueTrace s sendAPI events sent.call)
      [sent] (errorAfter env.completion) (afterSend s t sendAPI env) := by
  intro sent
  have nonempty : t.readReg64 .x0 ≠ 0#64 := by
    intro zero
    have layout := (childDestination entry done).1
    rw [zero] at layout
    have eq := congrArg BitVec.toNat layout
    change 0 = (sockaddr .windows socket.family dest).length % 2^64 at eq
    rw [Nat.mod_eq_of_lt (by have := layoutBound socket dest; omega)] at eq
    exact present eq.symm
  have prepared := sendSetup entry env (childValues entry done) (afterChildFrame entry done) nonempty
  exact ((childWalk entry env done).append prepared).append (retireSend entry env done)

def acceptedStart (s u : State) : State := (statusCmp s.pc u).setPC (sitePC s.pc 36)
def rejectedStart (s u : State) : State := (statusCmp s.pc u).setPC (sitePC s.pc 33)

theorem statusAccepted (s u : State) (h : (u.readReg64 .x0).truncate 32 ≠ 0xffffffff#32) :
    statusBranch s.pc u = acceptedStart s u := by
  unfold statusBranch acceptedStart
  rw [if_neg h]

theorem statusRejected (s u : State) (h : (u.readReg64 .x0).truncate 32 = 0xffffffff#32) :
    statusBranch s.pc u = rejectedStart s u := by
  unfold statusBranch rejectedStart
  rw [if_pos h]

def errorValue (s u : State) (errorAPI : Address) (env : Environment) (errno : UInt32) : State :=
  env.errorClobber.return errno.toBitVec (errorEntry s.pc errorAPI u)

def errorWord (s u : State) (errno : UInt32) : State :=
  regAt s 35 23 (errno.toBitVec.zeroExtend 64) u

theorem errorWord_step {sendAPI errorAPI table socket act s t}
    (entry : Entry sendAPI errorAPI table socket act s) (env : Environment) (errno : UInt32)
    (stable : MemoryFrame s t) (live : t.status = .Running) (pc : t.pc = sitePC s.pc 34)
    (value : (t.readReg64 .x0).truncate 32 = errno.toBitVec) :
    Replay env s.pc (continuation s) sendAPI errorAPI .reported t
      [.ordinary ⟨sitePC s.pc 34, none, none⟩] [] .reported (errorWord s t errno) := by
  have compute : (program s.pc).evalInst instructions[34]! t = errorWord s t errno := by
    change execLogicalShift .W32 .ORR (.gpr 23) .xzr .x0 .LSL 0 t = _
    refine Eq.trans ?_ (reg_next s t 34 23 _ pc)
    simp [execLogicalShift, evalLogical, shiftVal, State.readReg, State.writeReg,
      State.readReg32, shift32, show t.readReg64 .xzr = 0 from rfl, ← value]
  have step := retire entry env .reported ⟨34, by decide⟩ stable live pc compute
  change Replay env s.pc (continuation s) sendAPI errorAPI .reported t
    [.ordinary ⟨t.pc, none, none⟩] [] .reported _ at step
  rw [pc] at step
  exact step

theorem afterSendAmbient {sendAPI errorAPI table socket dest payload s t events}
    (entry : Entry sendAPI errorAPI table socket (.send dest payload) s) (env : Environment)
    (done : ChildDone s events t) : Ambient s (afterSend s t sendAPI env) := by
  have inherited := childAmbient entry done
  have pure : Ambient t (sendEntry s.pc sendAPI (b29 s t)) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
  exact inherited.transfer (pure.transfer (Volatile.ambient _ _ _))

theorem acceptOutcome {sendAPI errorAPI table socket dest payload s t events count}
    (entry : Entry sendAPI errorAPI table socket (.send dest payload) s) (env : Environment)
    (done : ChildDone s events t) (present : (sockaddr .windows socket.family dest).length ≠ 0)
    (replyEq : env.completion = .accepted count) (bounded : count ≤ payload.length) :
    let sent := effect socket dest payload s env.completion
    let u := acceptedStart s (afterSend s t sendAPI env)
    Outcome s (finishedState u) sendAPI errorAPI env .success
      ((issueTrace s sendAPI events sent.call ++ statusTrace s.pc) ++ epilogueTrace s) [sent] {} := by
  intro sent u
  let v := afterSend s t sendAPI env
  have walk := issueWalk entry env done present
  have phase : errorAfter env.completion = .success := by rw [replyEq]; rfl
  change Replay env s.pc (continuation s) sendAPI errorAPI .idle s
    (issueTrace s sendAPI events sent.call) [sent] (errorAfter env.completion) v at walk
  rw [phase] at walk
  have stable : MemoryFrame s v := afterChildFrame (t := t) entry done
  have live : v.status = .Running := (childValues entry done).live
  have pos : v.pc = sitePC s.pc 31 := rfl
  have opened := retireStatus (u := v) entry env .success stable live pos
  have low : (v.readReg64 .x0).truncate 32 = reply env.completion := reply_low _ _ _
  have notError : (v.readReg64 .x0).truncate 32 ≠ 0xffffffff#32 := by
    rw [low, replyEq]
    apply accepted_not_error (request := ⟨socket.descriptor, socket.identity, [], payload⟩) bounded
    exact entry.wellFormed.2
  rw [statusAccepted s v notError] at opened
  exact finishOutcome entry env _ (walk.append opened) stable (afterChildSaved (t := t) entry done)
    live (childValues entry done).sp rfl
    ((afterSendAmbient entry env done).transfer ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩)
    (childEvent (t := t) entry done)

theorem rejectOutcome {sendAPI errorAPI table socket dest payload s t events errno}
    (entry : Entry sendAPI errorAPI table socket (.send dest payload) s) (env : Environment)
    (done : ChildDone s events t) (present : (sockaddr .windows socket.family dest).length ≠ 0)
    (replyEq : env.completion = .rejected errno) :
    let sent := effect socket dest payload s env.completion
    let u := rejectedStart s (afterSend s t sendAPI env)
    let v := errorWord s (errorValue s u errorAPI env errno) errno
    Outcome s (finishedState (eventAt s 36 16 (errno.toBitVec.zeroExtend 64) v)) sendAPI errorAPI env .reported
      (((issueTrace s sendAPI events sent.call ++ statusTrace s.pc) ++ errorTrace s errorAPI ++ eventWriteTrace s) ++
        epilogueTrace s) [sent] {error := UInt64.ofNat errno.toNat} := by
  intro sent u v
  let start := afterSend s t sendAPI env
  let result := errorValue s u errorAPI env errno
  have walk := issueWalk entry env done present
  have phase : errorAfter env.completion = .pending errno := by rw [replyEq]; rfl
  change Replay env s.pc (continuation s) sendAPI errorAPI .idle s
    (issueTrace s sendAPI events sent.call) [sent] (errorAfter env.completion) start at walk
  rw [phase] at walk
  have stable : MemoryFrame s start := afterChildFrame (t := t) entry done
  have values := childValues entry done
  have live : start.status = .Running := values.live
  have exposed := retireStatus (u := start) entry env (.pending errno) stable live rfl
  have low : (start.readReg64 .x0).truncate 32 = reply env.completion := reply_low _ _ _
  have failed : (start.readReg64 .x0).truncate 32 = 0xffffffff#32 := by rw [low, replyEq]; rfl
  rw [statusRejected s start failed] at exposed
  have query := retireError (u := u) entry env errno stable live rfl
  have lowError : (result.readReg64 .x0).truncate 32 = errno.toBitVec :=
    reply_low env.errorClobber errno.toBitVec (errorEntry s.pc errorAPI u)
  have memError : MemoryFrame s result := afterChildFrame (t := t) entry done
  have liveError : result.status = .Running := values.live
  have atError : result.pc = sitePC s.pc 34 := rfl
  have err := errorWord_step (t := result) entry env errno memError liveError atError lowError
  have queried : Replay env s.pc (continuation s) sendAPI errorAPI (.pending errno) u
      (errorTrace s errorAPI) [] .reported v := by
    simpa only [errorTrace, List.append_assoc, List.singleton_append] using query.append err
  let recorded := UInt64.ofNat errno.toNat
  have canonical : recorded.toBitVec = errno.toBitVec.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    have small : errno.toNat < 2 ^ 64 := by have := errno.toBitVec.isLt; change errno.toNat < 2 ^ 32 at this; omega
    simp [recorded, BitVec.zeroExtend, Nat.mod_eq_of_lt small]
  have outputReg : v.readReg64 (.gpr 21) = (eventStorage s).base := values.event
  have store := writeStatus (t := v) entry env .reported stable live rfl outputReg recorded canonical.symm
  rw [canonical] at store
  have extended := (walk.append exposed).append (queried.append store)
  have earlier : Ambient s u :=
    (afterSendAmbient entry env done).transfer ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
  have toApi : Ambient u (errorEntry s.pc errorAPI u) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
  have fromApi := Volatile.ambient env.errorClobber (errorEntry s.pc errorAPI u) errno.toBitVec
  have still : Ambient s (eventAt s 36 16 (errno.toBitVec.zeroExtend 64) v) :=
    (earlier.transfer (toApi.transfer fromApi)).transfer ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
  have saved : Saved s v := afterChildSaved (t := t) entry done
  have initial : encodeEvent s v {} := childEvent (t := t) entry done
  have output := writtenEvent entry initial recorded
  rw [canonical] at output
  let ending := eventAt s 36 16 (errno.toBitVec.zeroExtend 64) v
  have newFrame : MemoryFrame s ending := eventFrame (t := v) entry stable 36 16 _ (by decide)
  have newSaved : Saved s ending := eventSaved (t := v) entry saved 36 16 _ (by decide)
  have newLive : ending.status = .Running := values.live
  have newSP : ending.sp = (frame s).base := values.sp
  have newPC : ending.pc = sitePC s.pc 36 := rfl
  have normalized : Replay env s.pc (continuation s) sendAPI errorAPI .idle s
      (((issueTrace s sendAPI events sent.call ++ statusTrace s.pc) ++ errorTrace s errorAPI) ++
        eventWriteTrace s) [sent] .reported ending := by
    simpa only [List.append_assoc, List.append_nil] using extended
  exact finishOutcome (t := ending) entry env _ normalized newFrame newSaved newLive newSP newPC still output

end Discv5.ShellSend.ARM64.Windows
