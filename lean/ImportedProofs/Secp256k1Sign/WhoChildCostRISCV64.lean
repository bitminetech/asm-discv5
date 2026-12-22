import ImportedProofs.Secp256k1Sign.WhoJourneyPairRISCV64
import ImportedProofs.Secp256k1Sign.WhoReplyCostRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RecordChange.RISCV64 (projection)
open Discv5.RecordBuild.RISCV64 (wrapperObservations)
open Discv5.PacketEncode.RISCV64 (ramView)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

set_option maxRecDepth 54000
set_option maxHeartbeats 5300000
attribute [local irreducible] PacketEncode.reference IDSign.reference publicKey

variable {layout other : TranslatedMemory} {ordinary memory : Addr → Prop}
    {r : Runtime layout ordinary} {d : Runtime other memory} {p : Placement}
    {m n m' n' : RegisterMachine} {s t : CPU} {i k : Input} {j : Fin 32}
    {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
    {code : Addr → Prop} {actual : Nat} {bind : Fin 32 → SendMessage.RISCV64.Binding}
    {a b c e : PartySpace}

open Discv5.PacketEncode.RISCV64 (translation)
open Discv5.Reseed.RISCV64 (PeerWrite)

variable {K : HandshakePlan}

noncomputable def KeyStates.charge (w : KeyStates) : Charge :=
  (⟨w.trace.search.length,3941⟩ : Charge) + Charge.fixed w.trace.randomTicks +
    ⟨w.trace.key.length,Crypto.Secp256k1.PublicKey.RISCV64.acceptedBound⟩

theorem AnswerRun.keyBound {w out} (h : AnswerRun r K i j code w out) :
    (w.charge).Fits := by
  obtain ⟨_,lookup,key⟩ := h.checked.result
  unfold KeyStates.charge
  apply Charge.Fits.add
  · apply Charge.Fits.add
    · exact lookup
    · exact Charge.fixed_fits _
  · exact key

noncomputable def KdfStates.charge (w : KdfStates) : Charge :=
  (⟨w.localTrace.length,226⟩ : Charge) + ⟨w.remoteTrace.length,226⟩ +
    ⟨w.log.steps,DeriveKeys.RISCV64.limit⟩

theorem KdfPath.bounded {w} (h : KdfPath r K i j pt s m w) :
    w.charge.Fits := by
  unfold KdfStates.charge
  apply Charge.Fits.add
  · apply Charge.Fits.add
    · exact h.first.le
    · exact h.second.le
  · exact h.bound

variable {H : AuthPlan}

noncomputable def AuthStates.charge (w : AuthStates) (H : AuthPlan) : Charge :=
  ⟨w.cost,IDSign.RISCV64.invocationBound H.program⟩

theorem AuthPath.bounded {w} (h : AuthPath r H i j pt keys s m w) :
    (w.charge H).Fits := by
  exact h.bound

end Discv5.OnWhoareyou.RISCV64
