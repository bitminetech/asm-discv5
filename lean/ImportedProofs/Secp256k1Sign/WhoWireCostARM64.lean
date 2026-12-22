import ImportedProofs.Secp256k1Sign.WhoCharge
import ImportedProofs.Secp256k1Sign.WhoWireARM64
import ImportedProofs.Discv5RequestsResend.ARM64Cost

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

open Discv5.PacketEncode.ARM64 (checkTrace instructionBound)
open Discv5.RequestsResend.ARM64 (Driver Boundary Allowance Event Execution)

variable {P : WirePlan} {w : WireStates}

def WireStates.allowance (w : WireStates) (l : LinkLayout) (i : Input) (j : Fin 32)
    (keys : SessionKeys) (code : Address → Prop) (extra : Nat) :=
  ∃ driver : Driver (forResend i).layout
      (forwarded i keys w.output) j (scanLoan i.layout code) (invokeSite l .resend w.delivery.copied),
    Boundary driver ∧ Execution driver w.events.scan w.delivery.scanned ∧
    ∃ ks, List.Forall₂ (Allowance driver)
      (RequestsResend.script (forResend i).layout (invokeSite l .resend w.delivery.copied).mem j) ks ∧ extra = ks.sum

noncomputable def WireStates.charge (w : WireStates) (l : LinkLayout) (P : WirePlan)
    (i : Input) (j : Fin 32) (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (t : State) (extra : Nat) : Charge :=
  let encoded : Charge :=
    ⟨w.history.steps (checkTrace P.children (encoder i j.val) t (OnWhoareyou.packet i j.val pt keys sig)).length,
      instructionBound (OnWhoareyou.packet i j.val pt keys sig)⟩
  encoded + ⟨w.events.queue.length,SendPacket.ARM64.executionBound (invokeSite l .send (afterEncoding l w.encoded))⟩ +
    ⟨w.events.nonce.length,64⟩ + ⟨(w.events.scan.map Event.steps).sum,extra⟩

theorem Transmitted.bounded (h : Transmitted l P s i j pt keys sig code t w) :
    ∃ extra, w.allowance l i j keys code extra ∧
      (w.charge l P i j pt keys sig t extra).Fits := by
  obtain ⟨driver,permit,_,run,_⟩ := h.delivered.run
  obtain ⟨ks,script,bound⟩ := (permit.env.bounded run).2
  refine ⟨ks.sum,⟨driver,permit,run,ks,script,rfl⟩,?_⟩
  unfold WireStates.charge
  apply Charge.Fits.add
  · apply Charge.Fits.add
    · apply Charge.Fits.add
      · exact h.packet.bound
      · exact h.queue
    · exact h.nonce
  · exact bound

end Discv5.OnWhoareyou.ARM64
