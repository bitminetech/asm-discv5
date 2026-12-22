import ImportedProofs.Secp256k1Sign.WhoJourneyPairARM64
import ImportedProofs.Secp256k1Sign.WhoReplySafetyARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

set_option maxHeartbeats 4200000
set_option maxRecDepth 46000
attribute [local irreducible] invokeSite PacketEncode.reference IDSign.reference publicKey

variable {l : LinkLayout} {s t u v : State} {i k : Input} {j : Fin 32}
    {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
    {code : Address → Prop} {actual : Nat} {bind : Fin 32 → SendMessage.ARM64.Binding}

open Discv5.PacketEncode.ARM64 (Peer)

variable {K : HandshakePlan}

open Crypto.Baseline (CallAccess BorrowScope Authority)

def KeyStates.safe (w : KeyStates) (l : LinkLayout) (K : HandshakePlan) (s : State) (i : Input) : Prop :=
  (∀ e ∈ w.search, RequestFind.ARM64.Granted (toLookup l s) e) ∧
  DrawSafe (target l s.pc .drawKey) K.auth.reply.draw.sha K.auth.reply.draw.copy (drawEntry l (dispatch l i w.found)) w.random ∧
  ∀ e ∈ w.key, CallAccess (Crypto.Secp256k1.PublicKey.ARM64.borrowScope (target l s.pc .publicKey) (invokeSite l .publicKey w.drawn)) (observedAccessEvent e)

theorem AnswerRun.keySafe {w out} (h : AnswerRun l K s i j code w out) :
    w.safe l K s i := by
  refine ⟨h.checked.arrived.run.safe.1,
    (_root_.ARM64.discv5_random.equal.memorySafety _ _ _ _ _ _ _ h.checked.start.grant h.checked.sampled.1.1).2.2,?_⟩
  exact h.checked.sampled.2.2.1.access

def KdfStates.safe (w : KdfStates) (l : LinkLayout) (K : HandshakePlan) (i : Input) (t : State) : Prop :=
  CopySafe (invokeSite l .copyLocal t) w.first w.localTrace ∧
  CopySafe (invokeSite l .copyRemote w.first) w.second w.remoteTrace ∧
  ∃ scope , KdfAccess K.kdf scope i (invokeSite l .derive w.second) ∧
    ∀ e ∈ w.log, CallAccess scope (observedAccessEvent e)

theorem KdfPath.safe {w} (h : KdfPath l K s i j pt t w) :
    w.safe l K i t := by
  have c := h.copies.copies
  obtain ⟨scope,grant,run⟩ := h.run
  exact ⟨_root_.ARM64.discv5_copy.equal.memorySafety _ _ _ c.first.entry c.first.ran,
    _root_.ARM64.discv5_copy.equal.memorySafety _ _ _ c.entry c.ran,scope,grant,run.access⟩

variable {H : AuthPlan}

def AuthStates.safe (w : AuthStates) (l : LinkLayout) (H : AuthPlan) (s : State) (i : Input) (t : State) : Prop :=
  ∃ (scope : BorrowScope) (a : Authority),
    SignGrant H.program a scope s i (invokeSite l .sign t) ∧
    ∀ e ∈ w.before ++ w.middle ++ w.after, CallAccess scope (observedAccessEvent e)

theorem AuthPath.safe {w} (h : AuthPath l H s i j pt keys t w) :
    w.safe l H s i t := by
  obtain ⟨scope,a,_,_,grant,run,_⟩ := h.call
  exact ⟨scope,a,grant.1,run.access⟩

end Discv5.OnWhoareyou.ARM64
