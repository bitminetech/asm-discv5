import ImportedProofs.Secp256k1Sign.WhoCharge
import ImportedProofs.Secp256k1Sign.WhoWireRISCV64
import ImportedProofs.Discv5RequestsResend.RISCV64Cost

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

open Discv5.PacketEncode.RISCV64 (checkTrace instructionBound)
open Discv5.RequestsResend.RISCV64 (Driver Boundary Allowance Event Execution)

variable {P : WirePlan} {w : WireStates}

def WireStates.allowance (w : WireStates) (r : Runtime layout ordinary) (P : WirePlan) (i : Input) (j : Fin 32)
    (keys : SessionKeys) (code : Addr → Prop) (extra : Nat) :=
  ∃ driver : Driver P.place (target r.link r.initial.pc .resend) (forResend i).layout
      (forwarded i keys w.output) j (scanLoan i.layout code) w.delivery.resend,
    Boundary driver ∧ Execution driver w.events.scan w.delivery.scanned ∧
    ∃ ks, List.Forall₂ (Allowance driver)
      (RequestsResend.script (forResend i).layout (ramView P.place w.delivery.resend) j) ks ∧ extra = ks.sum

noncomputable def WireStates.charge (w : WireStates) (r : Runtime layout ordinary) (P : WirePlan)
    (i : Input) (j : Fin 32) (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (n : RegisterMachine) (extra : Nat) : Charge :=
  let encoded : Charge :=
    ⟨w.history.steps (checkTrace P.linked P.place (target r.link r.initial.pc .encode) (encoder i j.val) n (OnWhoareyou.packet i j.val pt keys sig)).length,
      instructionBound (OnWhoareyou.packet i j.val pt keys sig)⟩
  encoded + ⟨w.events.queue.length,18000⟩ +
    ⟨w.events.nonce.length,86⟩ + ⟨(w.events.scan.map Event.steps).sum,extra⟩

theorem Transmitted.bounded (h : Transmitted r P i j pt keys sig code s m n w) :
    ∃ extra, w.allowance r P i j keys code extra ∧
      (w.charge r P i j pt keys sig n extra).Fits := by
  obtain ⟨driver,permit,_,run,_⟩ := h.delivered.run
  obtain ⟨ks,script,bound⟩ := (permit.env.bounded run).2
  refine ⟨ks.sum,⟨driver,permit,run,ks,script,rfl⟩,?_⟩
  unfold WireStates.charge
  apply Charge.Fits.add
  · apply Charge.Fits.add
    · apply Charge.Fits.add
      · exact h.packet.bound
      · exact h.queue
    · exact h.nonce.le
  · exact bound

end Discv5.OnWhoareyou.RISCV64
