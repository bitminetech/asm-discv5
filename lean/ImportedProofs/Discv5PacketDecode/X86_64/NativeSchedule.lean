import ImportedProofs.Discv5PacketDecode.X86_64.HandshakeRecordCopy

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event ReportedAccess)
open Crypto.AES128CTR.X86_64 (CtrScheduledRun WrapperInvocation)

inductive NativeEvent where
  | scalar (event : Event)
  | copy (event : Discv5.Copy.X86_64.Observation)
  | loadBE (event : Discv5.LoadBE.X86_64.Access)
  | ctr (event : Event)

inductive NativeSchedule (p : Program) (a : Authority) {scope : BorrowScope} (peer : Environment scope) :
    Nat → Cpu → List NativeEvent → Cpu → Prop where
  | finish (tick : Nat) (s : Cpu) : NativeSchedule p a peer tick s [] s
  | scalar {tick : Nat} {s u out : Cpu} {events : List Event} {rest : List NativeEvent}
      (run : Schedule p.wrapper p.calls a peer tick s events u)
      (later : NativeSchedule p a peer (tick + events.length) u rest out) :
    NativeSchedule p a peer tick s (events.map .scalar ++ rest) out
  | copy {tick : Nat} {s u out : Cpu} {events : List Discv5.Copy.X86_64.Observation} {rest : List NativeEvent}
      {link : Val} (run : CopySchedule.Scheduled p.copy link peer tick s events u)
      (later : NativeSchedule p a peer (tick + events.length) u rest out) :
    NativeSchedule p a peer tick s (events.map .copy ++ rest) out
  | loadBE {tick : Nat} {s u out : Cpu} {events : List Discv5.LoadBE.X86_64.Access} {rest : List NativeEvent}
      (run : LoadBESchedule.Scheduled p.loadBE peer tick s events u)
      (later : NativeSchedule p a peer (tick + events.length) u rest out) :
    NativeSchedule p a peer tick s (events.map .loadBE ++ rest) out
  | ctr {tick : Nat} {s u out : Cpu} {events : List Event} {rest : List NativeEvent}
      (call : WrapperInvocation p.ctr) (inner : call.Environment)
      (cpu : call.cpu = s) (authority : call.authority = ctrAuthority p.ctr s a)
      (memory : ∀ i state, inner.memory i state = peer.memory (tick + i) state)
      (interference : ∀ i state, inner.event i state = peer.event (tick + i) state)
      (run : CtrScheduledRun p.ctr call.authority inner 0 call.cpu events u)
      (authorized : ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2))
      (later : NativeSchedule p a peer (tick + events.length) u rest out) :
    NativeSchedule p a peer tick s (events.map .ctr ++ rest) out

theorem NativeSchedule.append {p : Program} {a : Authority} {scope : BorrowScope} {peer : Environment scope}
    {tick : Nat} {s u out : Cpu} {first last : List NativeEvent}
    (head : NativeSchedule p a peer tick s first u)
    (tail : NativeSchedule p a peer (tick + first.length) u last out) :
    NativeSchedule p a peer tick s (first ++ last) out := by
  induction head with
  | finish => simpa using tail
  | scalar run _ ih =>
    simp only [List.append_assoc]
    exact .scalar run (ih (by simpa only [List.length_append, List.length_map, Nat.add_assoc] using tail))
  | copy run _ ih =>
    simp only [List.append_assoc]
    exact .copy run (ih (by simpa only [List.length_append, List.length_map, Nat.add_assoc] using tail))
  | loadBE run _ ih =>
    simp only [List.append_assoc]
    exact .loadBE run (ih (by simpa only [List.length_append, List.length_map, Nat.add_assoc] using tail))

  | ctr call inner cpu authority memory interference run authorized _ ih =>
    simp only [List.append_assoc]
    exact .ctr call inner cpu authority memory interference run authorized
      (ih (by simpa only [List.length_append, List.length_map, Nat.add_assoc] using tail))

end Discv5.PacketDecode.X86_64
