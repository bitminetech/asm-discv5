import ImportedProofs.Secp256k1Sign.WhoJourneyPairARM64
import ImportedProofs.Secp256k1Sign.WhoReplyCostARM64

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

noncomputable def KeyStates.charge (w : KeyStates) (l : LinkLayout) (i : Input) : Charge :=
  let start := drawEntry l (dispatch l i w.found)
  (⟨w.search.length,3192⟩ : Charge) +
    ⟨w.random.length,Random.ARM64.stepsRequired start⟩ +
    ⟨w.key.length,Init.ARM64.KeyCall.budget⟩

theorem AnswerRun.keyBound {w out} (h : AnswerRun l K s i j code w out) :
    (w.charge l i).Fits := by
  unfold KeyStates.charge
  apply Charge.Fits.add
  · apply Charge.Fits.add
    · exact h.search
    · have entry := h.checked.start.grant
      exact ((Random.ARM64.Completed.result entry h.checked.sampled.1.1).length entry).le
  · exact h.key

noncomputable def KdfStates.charge (w : KdfStates) : Charge :=
  (⟨w.localTrace.length,164⟩ : Charge) + ⟨w.remoteTrace.length,164⟩ +
    ⟨w.log.length,DeriveKeys.ARM64.limit⟩

theorem KdfPath.bounded {w} (h : KdfPath l K s i j pt t w) :
    w.charge.Fits := by
  unfold KdfStates.charge
  apply Charge.Fits.add
  · apply Charge.Fits.add
    · exact h.first
    · exact h.second
  · exact h.bound

variable {H : AuthPlan}

noncomputable def AuthStates.charge (w : AuthStates) (l : LinkLayout) (H : AuthPlan) (t : State) : Charge :=
  ⟨(w.before ++ w.middle ++ w.after).length,
    IDSign.ARM64.beforeBound + Crypto.Secp256k1.Sign.ARM64.instructionBudget false .linux
      (IDSign.ARM64.signAddress (invokeSite l .sign t).pc H.program) + IDSign.ARM64.afterBound⟩

theorem AuthPath.bounded {w} (h : AuthPath l H s i j pt keys t w) :
    (w.charge l H t).Fits := by
  obtain ⟨_,_,_,_,_,run,_⟩ := h.call
  exact run.bound

end Discv5.OnWhoareyou.ARM64
