import ImportedProofs.Secp256k1Sign.WhoJourneyPairX86_64
import ImportedProofs.Secp256k1Sign.WhoReplyCostX86_64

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

noncomputable def KeyStates.charge (w : KeyStates) (l : LinkLayout) (K : HandshakePlan) (s : Cpu) (i : Input) : Charge :=
  let start := drawEntry l (dispatch l i w.found)
  (⟨w.search.length,4053⟩ : Charge) +
    ⟨w.random.length,(Random.X86_64.publicTrace (target l s.rip .drawKey) K.auth.reply.draw.sha start).length⟩ +
    ⟨w.key.length,Init.X86_64.KeyCall.budget⟩

theorem AnswerRun.keyBound {w out} (h : AnswerRun l K owner s i j code w out) :
    (w.charge l K s i).Fits := by
  unfold KeyStates.charge
  apply Charge.Fits.add
  · apply Charge.Fits.add
    · exact h.search
    · exact (congrArg List.length h.checked.sampled.1.1.1).le
  · exact h.key

noncomputable def KdfStates.charge (w : KdfStates) : Charge :=
  (⟨w.localTrace.length,36⟩ : Charge) + ⟨w.remoteTrace.length,36⟩ +
    ⟨w.log.length,DeriveKeys.X86_64.limit⟩

theorem KdfPath.bounded {w} (h : KdfPath l K s i j pt t w) :
    w.charge.Fits := by
  unfold KdfStates.charge
  apply Charge.Fits.add
  · apply Charge.Fits.add
    · exact h.first.le
    · exact h.second.le
  · exact h.bound

variable {H : AuthPlan}

noncomputable def AuthStates.charge (w : AuthStates) (l : LinkLayout) (H : AuthPlan) (t : Cpu) : Charge :=
  ⟨w.events.length,IDSign.X86_64.budget H.program (invokeSite l .sign t)⟩

theorem AuthPath.bounded {w} (h : AuthPath l H s i j pt keys t w) :
    (w.charge l H t).Fits := by
  exact h.bound

end Discv5.OnWhoareyou.X86_64
