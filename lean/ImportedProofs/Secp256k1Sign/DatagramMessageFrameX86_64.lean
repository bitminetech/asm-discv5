import ImportedProofs.Secp256k1Sign.DatagramCallerChain
import ImportedProofs.Secp256k1Sign.DatagramCallerReplayX86_64

namespace Discv5.OnMessagePacket.X86_64
open X86 Discv5.Baseline
open Discv5.OnDatagram (through_calls)
open Discv5.OnDatagram.X86_64 (message_keep)
open NodeAdd.X86_64 (Access)
open SendMessage (Layout Every)

set_option maxRecDepth 46000
set_option maxHeartbeats 4200000

variable {auth : MsgFinish.X86_64.Authority} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t : Cpu} {i : Input} {c : Driver auth l code d b initial}
  {a : Part Access} {e : Event} {es : List Event} {p : Address}

/-- The caller loans only the regions used by the current operation. -/
def CallerFree (i : Input) (c : Driver auth l code d b initial) (a : Part Access) (s : Cpu) (p : Address) : Prop :=
  match a with
  | .native _ => ¬localByte l initial p
  | .session => ¬(SessionFind.X86_64.stack s).Contains p
  | .decrypt _ => ¬(MessageDecrypt.X86_64.wrapperStack s).Contains p ∧
      ¬(MessageDecrypt.X86_64.messageBuffer s 1304).Contains p
  | .dispatch _ => code p ∧ ¬(HandleMessage.X86_64.stack s).Contains p
  | .scan _ => ¬ChallengeFind.X86_64.WriteRegion s p
  | .create _ => ¬ChallengeNew.X86_64.Written s p
  | .send .. => ¬(c.sender.scope s i.capacity).exclusive p

theorem caller_byte (env : Entry c i) (proof : Audit c i a s e t)
    (rights : Every (Allowed l initial) e.localOps) (free : CallerFree i c a s p) :
    t.mem.read p = s.mem.read p := by
  cases proof with
  | native path =>
    exact message_keep path rights p free
  | session entry path _ _ =>
    exact (_root_.X86_64.discv5_session_find.equal.memorySafety
      _ s t _ entry path).2 p free
  | decrypt call entry path ret _ _ =>
    obtain ⟨_,_,run,result,_⟩ := MessageDecrypt.X86_64.native_serial entry
    obtain ⟨rfl,rfl⟩ := MessageDecrypt.X86_64.returned_unique env.boundary.host.images path run ret
      (result.abi.pc.trans call.link)
    exact result.outside p free.1 free.2
  | dispatch entry path _ _ _ =>
    exact HandleMessage.X86_64.outer_bytes entry path free.1 free.2
  | scan entry path _ _ =>
    exact (_root_.X86_64.discv5_challenge_find.equal.memorySafety
      _ s t _ entry path).2.1 p free
  | create entry path _ _ =>
    exact (_root_.X86_64.discv5_challenge_new.equal.memorySafety _ _ _ s t _ entry path).1 p free
  | send entry path _ _ =>
    exact (_root_.X86_64.discv5_send_whoareyou.equal.disclosure
      _ _ i.capacity s t _ _ env.boundary.host.links entry path).2 p free

theorem DatagramCall.keep (h : DatagramCall c i es t)
    (away : ∀ a more x, Reached c i (a :: more) x → CallerFree i c a x p) :
    t.mem.read p = initial.mem.read p := by
  refine through_calls h.audited ⟨[],[],rfl,.nil initial⟩ (raw_step (c := c) (i := i))
    (localOps := Event.localOps) h.safe.mapped.owned (fun z => z.mem.read p) ?_
  intro op more x event y here one rights
  exact caller_byte h.entry one rights (away op more x here)

end Discv5.OnMessagePacket.X86_64
