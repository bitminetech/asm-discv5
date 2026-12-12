import Proofs.Discv5ShellSendARM64MacOSIssue

namespace Discv5.ShellSend.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr (sockaddr)

set_option maxRecDepth 6500

theorem sendReturns {loader table socket dest payload s t trace}
    (entry : Entry loader table socket (.send dest payload) s)
    (atSend : SendBoundary loader env socket dest payload s t trace)
    (tls : errorAfter env.completion = .pending → t.mem.canWrite loader.threadErrno 4 = true ∧ t.mem.canWrite loader.legacyErrno 4 = true) :
    Replay env loader s.pc (continuation s) .idle t [.send t.pc (arguments t)]
      [transferred env.completion t] (errorAfter env.completion) (sendReturn loader env t) := by
  have apart : t.pc ≠ continuation s := by
    rw [atSend.target]
    intro same
    have h := entry.distinctReturns
    simp [same] at h
  exact .send atSend.live apart atSend.target atSend.link atSend.grants tls (.done _ _)

theorem normalReplyPC (env : Environment) (loader : Loader) (s t : State)
    (link : t.readReg64 .lr = importResume s.pc .sendto) :
    (sendReturn loader env t).pc = sitePC s.pc 30 := by
  cases h : env.completion <;> simpa [sendReturn, h, Volatile.return, State.setMem] using link

def acceptedTrace (loader : Loader) (s : State) (before : List Observation) (call : SendCall) :
    List Observation :=
  before ++ [Observation.send (loader.api .sendto) call] ++
    [.ordinary ⟨sitePC s.pc 30, none, none⟩] ++ epilogueTrace s

theorem acceptance {loader table socket dest payload s t trace}
    (entry : Entry loader table socket (.send dest payload) s)
    (atSend : SendBoundary loader env socket dest payload s t trace) {count : Nat}
    (completion : env.completion = .accepted count) (countBound : count ≤ payload.length) :
    ∃ u events, Returned env loader s u events [transferred env.completion t] {} ∧ events.length ≤ 74 ∧ events = acceptedTrace loader s trace (arguments t) := by
  have native := sendReturns entry atSend (by simp [completion, errorAfter])
  let reply := sendReturn loader env t
  let tail := reply.setPC (sitePC s.pc 35)
  have mem : reply.mem = t.mem := by simp [reply, sendReturn, completion, Volatile.return]
  have pc : reply.pc = sitePC s.pc 30 := normalReplyPC env loader s t atSend.link
  have live : reply.status = .Running := by simpa [reply, sendReturn, completion, Volatile.return] using atSend.live
  have sp : reply.sp = (frame s).base := by simpa [reply, sendReturn, completion, Volatile.return] using atSend.stack
  have reg : reply.readReg64 .x0 = BitVec.ofNat 64 count := by
    simp [reply, sendReturn, completion, Volatile.return, MacOS.reply, State.readReg64, RegFile.read]
  have sign : (reply.readReg64 .x0)[63] = false := by
    rw [reg]
    have len := entry.wellFormed.2
    have bound : count < 2^63 := by omega
    simp only [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show count < 2^64 by omega)]
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have d : count / 2^63 = 0 := Nat.div_eq_of_lt bound
    simp [d]
  have stable : MemoryFrame loader s reply := by simpa only [MemoryFrame, mem] using atSend.frame
  have step : (program s.pc).evalInst instructions[30]! reply = tail := by
    change (if (reply.readReg64 .x0)[63] == false then reply.setPC (reply.pc + 20#64)
      else reply.advancePC) = _
    rw [sign, pc]
    simp only [BEq.rfl, if_true]
    change reply.setPC (sitePC s.pc 30 + 20#64) = _
    unfold tail sitePC
    rw [BitVec.add_assoc]
    rfl
  have branch := retire entry env .success ⟨30, by decide⟩ stable live pc step
  have phase : errorAfter env.completion = .success := by simp [completion, errorAfter]
  rw [phase] at native
  have path := atSend.walk.append native
  have final := path.append branch
  have preserved : Saved s tail := by simpa only [Saved, tail, State.setPC, mem] using atSend.saved
  have frame : MemoryFrame loader s tail := stable
  have event : encodeEvent s tail {} := by simpa only [encodeEvent, tail, State.setPC, mem] using atSend.initializedEvent
  have finished := finishes entry env .success final frame preserved live sp rfl event
  refine ⟨_, _, finished, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil, epilogueTrace]
    have bound := atSend.bound
    omega
  · unfold acceptedTrace
    change trace ++ [Observation.send t.pc (arguments t)] ++
      [.ordinary ⟨reply.pc, none, none⟩] ++ epilogueTrace s = _
    rw [atSend.target, pc]

end Discv5.ShellSend.ARM64.MacOS
