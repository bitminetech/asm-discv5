import ImportedProofs.Secp256k1Sign.WhoJourneyPairX86_64
import ImportedProofs.Secp256k1Sign.WhoReplySafetyX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView)
open Discv5.Baseline (Address)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Crypto.P256.PointLoad.X86_64 (parentTrace)

set_option maxHeartbeats 4200000
set_option maxRecDepth 46000
attribute [local irreducible] invokeSite PacketEncode.reference IDSign.reference publicKey

variable {l : LinkLayout} {s t u v : Cpu} {i k : Input} {j : Fin 32}
    {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
    {code : Address → Prop} {actual : Nat} {bind : Fin 32 → SendMessage.X86_64.Binding}

open Discv5.PacketEncode.X86_64 (Peer)

variable {K : HandshakePlan} {owner owner' : KeyOwner}

open Crypto.Baseline (CallAccess BorrowScope Authority)

def KeyStates.safe (w : KeyStates) (l : LinkLayout) (K : HandshakePlan) (owner : KeyOwner) (s : Cpu) : Prop :=
  (∀ e ∈ w.search, RequestFind.X86_64.Granted owner.find (toLookup l s) e) ∧
  Random.X86_64.AuthorizedTrace K.auth.reply.draw.wire.auth w.random ∧
  ∀ e ∈ w.key, CallAccess owner.scope (Crypto.X86_64.ReportedAccess e.1 e.2.1 e.2.2)

theorem AnswerRun.keySafe {w out} (h : AnswerRun l K owner s i j code w out) :
    w.safe l K owner s := by
  refine ⟨h.checked.arrived.run.safe.1,
    (_root_.X86_64.discv5_random.equal.memorySafety _ _ _ _ _ _ _ h.checked.start.grant h.checked.sampled.1.1).2,?_⟩
  obtain ⟨_,_,⟨_,_,key⟩,_⟩ := h.checked.sampled
  exact key.ran.accesses

def KdfStates.safe (w : KdfStates) (l : LinkLayout) (K : HandshakePlan) (i : Input) (t : Cpu) : Prop :=
  CopySafe K.auth.reply.draw.wire.copy (invokeSite l .copyLocal t) w.first w.localTrace ∧
  CopySafe K.auth.reply.draw.wire.copy (invokeSite l .copyRemote w.first) w.second w.remoteTrace ∧
  ∃ scope auth , KdfAccess K.kdf scope auth i (invokeSite l .derive w.second) ∧
    DeriveKeys.X86_64.Safe K.kdf (invokeSite l .derive w.second) auth scope (invokeSite l .derive w.second) w.log w.out

theorem KdfPath.safe {w} (h : KdfPath l K s i j pt t w) :
    w.safe l K i t := by
  have c := h.copies.copies
  obtain ⟨scope,auth,grant,run⟩ := h.run
  exact ⟨_root_.X86_64.discv5_copy.equal.memorySafety _ _ _ _ c.first.entry c.first.ran,
    _root_.X86_64.discv5_copy.equal.memorySafety _ _ _ _ c.entry c.ran,scope,auth,grant,run.path⟩

variable {H : AuthPlan}

def AuthStates.safe (w : AuthStates) (l : LinkLayout) (H : AuthPlan) (s : Cpu) (i : Input) (t : Cpu) : Prop :=
  ∃ c : IDSign.X86_64.Invocation H.program H.base,
    c.cpu = (invokeSite l .sign t) ∧ SignAccess c.outer s i c.cpu ∧
    ∀ e ∈ w.events, CallAccess c.outer (IDSign.X86_64.InstructionObservation.access e)

theorem AuthPath.safe {w} (h : AuthPath l H s i j pt keys t w) :
    w.safe l H s i t := by
  obtain ⟨c,_,_,eq,grant,sch,_⟩ := h.call
  exact ⟨c,eq,grant.1,sch.1.access⟩

end Discv5.OnWhoareyou.X86_64
