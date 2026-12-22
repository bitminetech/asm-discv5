import ImportedProofs.Secp256k1Sign.DatagramCallerChain
import ImportedProofs.Secp256k1Sign.DatagramCallerReplayARM64

namespace Discv5.OnMessagePacket.ARM64
open Arm64 Discv5.Baseline
open Discv5.OnDatagram (through_calls)
open Discv5.OnDatagram.ARM64 (message_keep)
open Bucket.ARM64 (Access)
open Crypto.ARM64.Imported (read8_of_cell)
open SendMessage (Layout Every)

set_option maxRecDepth 46000
set_option maxHeartbeats 4200000

variable {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t : State} {i : Input} {c : Driver l code d b initial}
  {a : Part Access} {e : Event} {es : List Event} {p : Address}

/-- The caller loans only the regions used by the current operation. -/
def CallerFree (c : Driver l code d b initial) (a : Part Access) (s : State) (p : Address) : Prop :=
  match a with
  | .native _ => ¬localByte l initial p
  | .session => ¬(SessionFind.ARM64.stack s).Contains p
  | .decrypt _ => ¬(MessageDecrypt.ARM64.parentScope (childPC initial.pc (targetChild .decrypt))
      c.decryptCopy c.gcm s 1304 1304).exclusive p
  | .dispatch _ => code p ∧ ¬(Bucket.ARM64.stack s).Contains p
  | .scan _ => ¬ChallengeFind.ARM64.WriteRegion s p
  | .create _ => ¬ChallengeNew.ARM64.Written s p
  | .send .. => SendWhoareyou.ARM64.OutsideLocals s p ∧
      ¬(SendWhoareyou.ARM64.actionRecord s).Contains p ∧ ¬(SendWhoareyou.ARM64.actionCount s).Contains p

theorem caller_byte (env : Entry c i) (visit : Visited c i s) (proof : Audit c i a s e t)
    (rights : Every (Allowed l initial) e.localOps) (free : CallerFree c a s p) :
    t.mem.read8 p = s.mem.read8 p := by
  cases proof with
  | native path =>
    have loaded := env.boundary.host.platform.image s visit
    exact read8_of_cell p (message_keep path rights loaded env.grants.apart
      (fun _ _ => rfl) p free)
  | session entry path _ _ =>
    exact read8_of_cell p ((_root_.ARM64.discv5_session_find.equal.memorySafety
      s t _ entry path).2.1 p free)
  | decrypt _ _ path _ _ safe =>
    apply read8_of_cell
    apply ENRDecode.ARM64.cryptoUnwritten path p
    exact fun op hit wrote => free ((safe op hit).2.1 p wrote)
  | dispatch entry path _ _ _ =>
    exact HandleMessage.ARM64.outer_bytes entry path free.1 free.2
  | scan entry path _ _ =>
    exact read8_of_cell p ((_root_.ARM64.discv5_challenge_find.equal.memorySafety
      s t _ entry path).2.1 p free)
  | create entry path _ _ =>
    exact read8_of_cell p ((_root_.ARM64.discv5_challenge_new.equal.memorySafety
      _ _ s t _ entry path).1.kept p free)
  | send entry path _ _ =>
    exact read8_of_cell p (_root_.ARM64.discv5_send_whoareyou.equal.disclosure
      s t _ _ _ _ _ _ _ entry path p free.1 (fun _ _ => free.2))

theorem DatagramCall.keep (h : DatagramCall c i es t)
    (away : ∀ a more x, Reached c i (a :: more) x → CallerFree c a x p) :
    t.mem.read8 p = initial.mem.read8 p := by
  refine through_calls h.audited ⟨[],[],rfl,.nil initial⟩ (raw_step (c := c) (i := i))
    (localOps := Event.localOps) h.safe.mapped.owned (fun z => z.mem.read8 p) ?_
  intro op more x event y here one rights
  exact caller_byte h.entry ⟨_,here⟩ one rights (away op more x here)

end Discv5.OnMessagePacket.ARM64
