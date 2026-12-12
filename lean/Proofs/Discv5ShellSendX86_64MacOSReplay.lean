import Models.Discv5ShellSendX86_64MacOSReplay
import Proofs.Discv5ShellSendX86_64MacOSNative

namespace Discv5.ShellSend.X86_64.MacOS

open X86

theorem Edge.away {api g table socket base stop p s trace effects q t}
    (edge : Edge api g table socket base stop p s trace effects q t) :
    s.rip ≠ stop := by
  cases edge with
  | instruction _ _ away => exact away
  | child away => exact away
  | send away => exact away
  | errno away => exact away

theorem Replay.firstReturn {api g table socket base stop p s trace effects q t}
    (run : Replay api g table socket base stop p s trace effects q t) (stopPC : s.rip = stop) :
    t = s ∧ p = q ∧ trace = [] ∧ effects = [] := by
  cases run with
  | empty => exact ⟨rfl, rfl, rfl, rfl⟩
  | extend next _ => exact False.elim (next.away stopPC)

theorem Edge.peer {api g table socket base stop p s trace effects q t}
    (edge : Edge api g table socket base stop p s trace effects q t)
    (fd : UInt64) (other : Option Nat) (peer : PeerMayReplace socket fd) :
    Edge api g (replace table fd other) socket base stop p s trace effects q t := by
  cases edge with
  | instruction site live away pc fetch step => exact .instruction site live away pc fetch step
  | child away pc done => exact .child away pc done
  | send away native => exact .send away (native_send_peer native fd other peer)
  | errno away native => exact .errno away native

theorem Replay.peer {api g table socket base stop p s trace effects q t}
    (run : Replay api g table socket base stop p s trace effects q t)
    (fd : UInt64) (other : Option Nat) (peer : PeerMayReplace socket fd) :
    Replay api g (replace table fd other) socket base stop p s trace effects q t := by
  induction run with
  | empty => exact .empty _ _
  | extend edge _ tail => exact .extend (edge.peer fd other peer) tail

theorem Handoff.peer {api g table socket s trace cancel}
    (run : Handoff api g table socket s trace cancel)
    (fd : UInt64) (other : Option Nat) (peer : PeerMayReplace socket fd) :
    Handoff api g (replace table fd other) socket s trace cancel := by
  cases run with
  | atSend before running native =>
    exact .atSend (before.peer fd other peer) running (native_send_peer native fd other peer)

def Phase.issued : Phase → Nat
  | .idle => 0
  | .accepted | .errorPending _ | .errorRead => 1

def sendsCount (trace : List Observation) : Nat :=
  (trace.filter fun e => match e with | .send .. => true | _ => false).length

theorem Edge.sendCount {api g table socket base stop p s trace effects q t}
    (edge : Edge api g table socket base stop p s trace effects q t) :
    p.issued + effects.length = q.issued ∧ sendsCount trace = effects.length := by
  cases edge with
  | instruction site live away pc fetch step => exact ⟨rfl, rfl⟩
  | child away pc done => simp [sendsCount, List.filter_map, Function.comp_def]
  | @send s t c away native => cases c <;> exact ⟨rfl, rfl⟩
  | errno away native => exact ⟨rfl, rfl⟩

theorem Replay.sendCount {api g table socket base stop p s trace effects q t}
    (run : Replay api g table socket base stop p s trace effects q t) :
    p.issued + effects.length = q.issued ∧ sendsCount trace = effects.length := by
  induction run with
  | empty => exact ⟨rfl, rfl⟩
  | extend edge _ tail =>
    have head := edge.sendCount
    simp only [List.length_append, sendsCount, List.filter_append] at tail head ⊢
    omega

theorem Finished.atMostOneSend {api g table socket s t trace effects}
    (run : Finished api g table socket s t trace effects) :
    sendsCount trace = effects.length ∧ effects.length ≤ 1 := by
  obtain ⟨p, replay, _⟩ := run
  obtain ⟨balance,count⟩ := replay.sendCount
  exact ⟨count, by cases p <;> simp_all [Phase.issued]⟩

end Discv5.ShellSend.X86_64.MacOS
