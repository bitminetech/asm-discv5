import Proofs.Discv5ShellSendX86_64MacOSPublic

namespace Discv5.ShellSend.X86_64.MacOS

open X86 Discv5.Baseline
open Discv5.ShellSockaddr (sockaddr)
open Discv5.ShellSend.X86_64.Linux (actionShape)

def publicEvent (socket : Socket) (act : Action) (reply : Completion) : SentEvent :=
  match route .macos socket act with
  | .rejected event => event
  | .issue _ => {error := reply.error}

theorem event_value {socket act reply status event effects}
    (result : Result .macos socket act status event effects) (compatible : Compatible reply effects) :
    event = publicEvent socket act reply := by
  cases result with
  | rejected route => simp only [publicEvent, route]
  | @os request completion route _ =>
    have same : completion = reply := compatible (request, completion) (by simp)
    simp only [publicEvent, route, same]

theorem event_public {api peer socket other act next s u reply otherReply}
    (pub : PublicEq api peer s u socket other act next reply otherReply) :
    publicEvent socket act reply = publicEvent other next otherReply := by
  have shape := pub.shape
  cases act <;> cases next <;> simp [actionShape] at shape
  · rfl
  · rename_i a p b q
    have common := layout_public pub.family shape.1
    change (sockaddr .macos socket.family a).length = (sockaddr .macos other.family b).length at common
    simp only [publicEvent, route, common]
    by_cases h : (sockaddr .macos other.family b).length = 0 <;> simp [h, pub.error]

theorem returning_disclosure {api peer g h table nextTable socket other act next s u t v
    trace alternate effects otherEffects reply otherReply}
    (left : ScopedEntry api g table socket act s) (right : ScopedEntry peer h nextTable other next u)
    (ready : Ready socket act reply) (peerReady : Ready other next otherReply)
    (pub : PublicEq api peer s u socket other act next reply otherReply)
    (run : Finished api g table socket s t trace effects)
    (again : Finished peer h nextTable other u v alternate otherEffects)
    (leftReply : Compatible reply effects) (rightReply : Compatible otherReply otherEffects) :
    trace = alternate ∧ t.regs.rax = v.regs.rax ∧ ∃ event,
      Linux.encodeEvent s t event ∧ Linux.encodeEvent u v event ∧ Frame api s t ∧ Frame peer u v := by
  obtain ⟨event, ret, encode, result, _, observed⟩ := returned_reference left ready run leftReply
  obtain ⟨otherEvent, peerRet, peerEncode, peerResult, _, peerObserved⟩ :=
    returned_reference right peerReady again rightReply
  have agree := (event_value result leftReply).trans ((event_public pub).trans (event_value peerResult rightReply).symm)
  exact ⟨observed.trans ((expected_public left right ready peerReady pub).trans peerObserved.symm),
    ret.result.trans peerRet.result.symm, event, encode, agree ▸ peerEncode, ret.frame, peerRet.frame⟩

theorem cancelled_public {api peer g h table peerTable socket other s u a b p q trace alternate reason}
    (left : ScopedEntry api g table socket (.send a p) s)
    (right : ScopedEntry peer h peerTable other (.send b q) u)
    (pub : PublicEq api peer s u socket other (.send a p) (.send b q) (.accepted 0) (.accepted 0))
    (nonempty : (datagramLayout socket a).length ≠ 0)
    (peerNonempty : (datagramLayout other b).length ≠ 0)
    (run : Handoff api g table socket s trace reason)
    (again : Handoff peer h peerTable other u alternate reason) : trace = alternate := by
  have observed := issued_trace_public left right pub
  exact (run.canonical left nonempty).1.trans (observed.2.2.trans (again.canonical right peerNonempty).1.symm)

end Discv5.ShellSend.X86_64.MacOS
