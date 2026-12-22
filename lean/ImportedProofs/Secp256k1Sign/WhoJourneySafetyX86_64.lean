import ImportedProofs.Secp256k1Sign.WhoFinishedX86_64
import ImportedProofs.Secp256k1Sign.WhoChildSafetyX86_64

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

def Journey.children (z : Journey) (l : LinkLayout) (K : HandshakePlan) (owner : KeyOwner) (s : Cpu) (i : Input) (code : Address → Prop) : Prop :=
  match z with
  | .idle w => ∀ e ∈ w.trace, RequestFind.X86_64.Granted owner.find (toLookup l s) e
  | .answer _ w none => w.safe l K owner s
  | .answer _ w (some (_,a,none)) => w.safe l K owner s ∧ a.safe l K i (testedKey l w.out)
  | .answer _ w (some (_,a,some (_,b,none))) =>
    w.safe l K owner s ∧ a.safe l K i (testedKey l w.out) ∧ b.safe l K.auth s i (derivedState l a.out)
  | .answer j w (some (pt,a,some (keys,b,some (sig,v)))) =>
    w.safe l K owner s ∧ a.safe l K i (testedKey l w.out) ∧ b.safe l K.auth s i (derivedState l a.out) ∧
    v.safe l K.auth.reply s (signedState l b.out) i j pt keys sig code

theorem Performed.safe {z : Journey} (h : Performed l K owner s i code z) :
    z.children l K owner s i code := by
  cases z with
  | idle w =>
    exact h.1.before.run.safe.1
  | answer j w out =>
    change AnswerRun l K owner s i j code w out at h
    have key := h.keySafe
    have body := h.outcome
    rcases out with _ | ⟨pt,a,_ | ⟨keys,b,_ | ⟨sig,v⟩⟩⟩
    · exact key
    · exact ⟨key,body.kdf.safe⟩
    · exact ⟨key,body.kdf.safe,body.rest.outcome.signed.safe⟩
    · exact ⟨key,body.kdf.safe,body.rest.outcome.signed.safe,body.rest.outcome.rest.outcome.safe⟩

end Discv5.OnWhoareyou.X86_64
