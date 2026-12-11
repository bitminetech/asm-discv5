import Proofs.Discv5ShellSendARM64WindowsSend

namespace Discv5.ShellSend.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr (sockaddr)
open Discv5.ShellSockaddr.ARM64 (site_advance)

set_option maxRecDepth 5000
set_option maxHeartbeats 3200000

def enterImport (base : Address) (name : Import) (ret : Nat) (u : State) : State :=
  (u.writeReg64 .lr (sitePC base ret)).setPC (thunkPC base name)

def sendEntry (base sendAPI : Address) (u : State) : State :=
  atAPI base sendAPI .sendto (enterImport base .sendto 31 u)

def afterSend (s t : State) (sendAPI : Address) (env : Environment) : State :=
  env.sendClobber.return (reply env.completion) (sendEntry s.pc sendAPI (b29 s t))

theorem walkSendImport {sendAPI errorAPI table socket act s u}
    (entry : Entry sendAPI errorAPI table socket act s) (env : Environment)
    (stable : MemoryFrame s u) (live : u.status = .Running) (pc : u.pc = sitePC s.pc 30) :
    Replay env s.pc (continuation s) sendAPI errorAPI .idle u
      (.ordinary ⟨sitePC s.pc 30, none, none⟩ :: thunkTrace s.pc .sendto)
      [] .idle (sendEntry s.pc sendAPI u) := by
  have evaluation : (program s.pc).evalInst instructions[30]! u = enterImport s.pc .sendto 31 u := by
    change ((u.writeReg64 .lr (u.pc + 4#64)).setPC (u.pc + 3016#64)) = _
    rw [pc, show sitePC s.pc 30 + 4#64 = sitePC s.pc 31 from site_advance _ _,
      show sitePC s.pc 30 + 3016#64 = sendThunk s.pc by
      unfold sitePC sendThunk
      rw [BitVec.add_assoc]
      rfl]
    rfl
  have stepped := retire entry env .idle ⟨30, by decide⟩ stable live pc evaluation
  change Replay env s.pc (continuation s) sendAPI errorAPI .idle u
    [.ordinary ⟨u.pc, none, none⟩] [] .idle _ at stepped
  rw [pc] at stepped
  exact stepped.append (execute_thunk (u := enterImport s.pc .sendto 31 u) entry env .idle
    .sendto stable live rfl)

theorem sendEntry_args (base sendAPI : Address) (u : State) :
    arguments (sendEntry base sendAPI u) = arguments u := rfl

theorem sendEntry_mem (base sendAPI : Address) (u : State) :
    (sendEntry base sendAPI u).mem = u.mem := rfl

theorem exactSendEffect {sendAPI errorAPI table socket dest payload s t trace}
    (entry : Entry sendAPI errorAPI table socket (.send dest payload) s) (env : Environment)
    (done : Discv5.ShellSockaddr.ARM64.Completed .windows (childBase s.pc) (childReturn s.pc) (atChild s) trace t) :
    let layout := sockaddr .windows socket.family dest
    let call := nativeCall socket s payload.length layout.length
    let u := b29 s t
    arguments u = call ∧ call.Permitted u.mem ∧
      transferred env.completion u =
        ⟨call, payload, (List.range layout.length).map layout.byte, env.completion⟩ := by
  dsimp only
  let layout := sockaddr .windows socket.family dest
  let call := nativeCall socket s payload.length layout.length
  have stable := afterChildFrame entry done
  have args : arguments (b29 s t) = call := boundArguments entry stable (childDestination entry done).1
  have payloadRead := read_permission stable (entry.read (actionStorage s (.send dest payload)) (by simp))
    (off := 56) (width := payload.length) (by change 56 + payload.length ≤ 56 + payload.length; omega)
  have layoutFits : layout.length ≤ 32 := layoutBound socket dest
  have destinationRead := read_permission stable (entry.read (frame s) (by simp))
    (off := 0) (width := layout.length) (by change 0 + layout.length ≤ 192; omega)
  have fitsPayload : (BitVec.ofNat 32 payload.length).toNat = payload.length :=
    by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := entry.wellFormed.2; omega)]
  have fitsDestination : (BitVec.ofNat 32 layout.length).toNat = layout.length :=
    by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨args, ?_, ?_⟩
  · change call.Permitted t.mem
    unfold SendCall.Permitted call nativeCall
    simp only [fitsDestination, fitsPayload]
    exact ⟨True.intro, payloadRead, by simpa only [BitVec.add_zero] using destinationRead⟩
  · unfold transferred
    rw [args]
    change (⟨call, readBytes t.mem (s.readReg64 .x1 + 56#64) (BitVec.ofNat 32 payload.length).toNat,
      readBytes t.mem (sockaddrAddress s) (BitVec.ofNat 32 layout.length).toNat, env.completion⟩ : SendEffect) = _
    rw [fitsPayload, fitsDestination, payloadStable entry stable, destinationBytes entry done]

theorem retireSend {sendAPI errorAPI table socket dest payload s t trace}
    (entry : Entry sendAPI errorAPI table socket (.send dest payload) s) (env : Environment)
    (done : Discv5.ShellSockaddr.ARM64.Completed .windows (childBase s.pc) (childReturn s.pc) (atChild s) trace t) :
    let layout := sockaddr .windows socket.family dest
    let call := nativeCall socket s payload.length layout.length
    Replay env s.pc (continuation s) sendAPI errorAPI .idle (b29 s t)
      ([.ordinary ⟨sitePC s.pc 30, none, none⟩] ++ thunkTrace s.pc .sendto ++ [.send sendAPI call])
      [⟨call, payload, (List.range layout.length).map layout.byte, env.completion⟩]
      (errorAfter env.completion) (afterSend s t sendAPI env) := by
  intro layout call
  let u := b29 s t
  let api := sendEntry s.pc sendAPI u
  obtain ⟨args, permitted, effect⟩ := exactSendEffect entry env done
  have allowed : (arguments api).Permitted api.mem := by
    rw [sendEntry_args, sendEntry_mem, args]
    exact permitted
  have values := childValues entry done
  have apiLive : api.status = .Running := values.live
  have boundary : Replay env s.pc (continuation s) sendAPI errorAPI .idle api
      [.send sendAPI (arguments api)] [transferred env.completion api]
      (errorAfter env.completion) (afterSend s t sendAPI env) :=
    .send apiLive (Ne.symm entry.returnDifferent.1) rfl rfl allowed (.done _ _)
  have sameTransfer : transferred env.completion api = transferred env.completion u := by
    unfold transferred
    rw [sendEntry_args, sendEntry_mem]
  rw [sameTransfer, effect, sendEntry_args, args] at boundary
  have stable : MemoryFrame s u := afterChildFrame (t := t) entry done
  exact (walkSendImport (u := u) entry env stable values.live rfl).append boundary

def errorEntry (base errorAPI : Address) (u : State) : State :=
  atAPI base errorAPI .getError (enterImport base .getError 34 u)

theorem retireError {sendAPI errorAPI table socket act s u}
    (entry : Entry sendAPI errorAPI table socket act s) (env : Environment) (errno : UInt32)
    (stable : MemoryFrame s u) (live : u.status = .Running) (pc : u.pc = sitePC s.pc 33) :
    Replay env s.pc (continuation s) sendAPI errorAPI (.pending errno) u
      ([.ordinary ⟨sitePC s.pc 33, none, none⟩] ++ thunkTrace s.pc .getError ++ [.getError errorAPI])
      [] .reported (env.errorClobber.return errno.toBitVec (errorEntry s.pc errorAPI u)) := by
  have evaluation : (program s.pc).evalInst instructions[33]! u = enterImport s.pc .getError 34 u := by
    change ((u.writeReg64 .lr (u.pc + 4#64)).setPC (u.pc + 2980#64)) = _
    rw [pc, show sitePC s.pc 33 + 4#64 = sitePC s.pc 34 from site_advance _ _,
      show sitePC s.pc 33 + 2980#64 = errorThunk s.pc by
      unfold sitePC errorThunk
      rw [BitVec.add_assoc]
      rfl]
    rfl
  have stepped := retire entry env (.pending errno) ⟨33, by decide⟩ stable live pc evaluation
  change Replay env s.pc (continuation s) sendAPI errorAPI (.pending errno) u
    [.ordinary ⟨u.pc, none, none⟩] [] (.pending errno) _ at stepped
  rw [pc] at stepped
  have walked := execute_thunk (u := enterImport s.pc .getError 34 u) entry env (.pending errno)
    .getError stable live rfl
  have boundary : Replay env s.pc (continuation s) sendAPI errorAPI (.pending errno)
      (errorEntry s.pc errorAPI u) [.getError errorAPI] [] .reported
      (env.errorClobber.return errno.toBitVec (errorEntry s.pc errorAPI u)) :=
    .getError live (Ne.symm entry.returnDifferent.2) rfl rfl (.done _ _)
  exact stepped.append (walked.append boundary)

end Discv5.ShellSend.ARM64.Windows
