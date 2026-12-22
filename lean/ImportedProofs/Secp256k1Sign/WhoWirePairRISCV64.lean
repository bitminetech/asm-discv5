import ImportedProofs.Secp256k1Sign.WhoWireRISCV64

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

variable {P : WirePlan}

theorem AtEncoder.transmit (a : AtEncoder r i j.val pt keys sig s m n)
    (b : AtEncoder d k j.val qt keys' sig' t m' n')
    (h : DeliveryInput i j pt keys sig code) (g : DeliveryInput k j qt keys' sig' code)
    (left : WireAccess r P i j pt keys sig code s m n)
    (right : WireAccess d P k j qt keys' sig' code t m' n')
    (pub : Public i k) (common : Common r d)
    (one two : Nat → Option (PeerWrite (translation P.place
      (PacketEncode.packetScope (encoder i j.val) i.layout.frame (SendMessage.encoderLoan i.layout code)).protected
      (PacketEncode.packetScope (encoder i j.val) i.layout.frame (SendMessage.encoderLoan i.layout code)).exclusive) P.place.ordinary))
    (tick tick' : Nat) :
    ∃ X Y, Transmitted r P i j pt keys sig code s m n X ∧
      Transmitted d P k j qt keys' sig' code t m' n' Y ∧
      X.observations r P i j pt keys sig s n =
        Y.observations d P k j qt keys' sig' t n' ∧
      RequestsResend.Releases (forResend i).layout (scanLoan i.layout code)
        (RequestsResend.reference i.mem (forResend i).layout (forwarded i keys X.output) (request i j.val))
        (RequestsResend.reference k.mem (forResend k).layout (forwarded k keys' Y.output) (request k j.val))
        (ramView P.place X.delivery.resend) (ramView P.place Y.delivery.resend) (ramView P.place X.delivery.scanned) (ramView P.place Y.delivery.scanned) := by
  have ep := (h.send pub).toEncoderPublic
  obtain ⟨xs,ys,U,V,W,Z,ran,ran',first,second,lim,lim',matchTrace,test⟩ :=
    a.pair b h.valid g.valid h.pending g.pending common ep left.rights right.rights
      one two tick tick'
  have oneRun : EncodedPacket r P i j pt keys sig code s m n xs U W :=
    ⟨a,left.rights,⟨one,tick,ran⟩,lim,first⟩
  have twoRun : EncodedPacket d P k j qt keys' sig' code t m' n' ys V Z := by
    refine ⟨b,right.rights,?_,?_,second⟩
    · rw [← ep.encoder_eq,← ep.layout,← common.link,← common.pc]
      exact ⟨two,tick',ran'⟩
    · rw [← ep.encoder_eq,← common.link,← common.pc]
      exact lim'
  obtain ⟨out,out',A,B,tr,leftRun,rightRun,events,bound,nonce,scan,released⟩ :=
    first.deliver second h g (left.deliver oneRun) (right.deliver twoRun) pub common
  refine ⟨⟨xs,U,W,out,A,tr⟩,⟨ys,V,Z,out',B,tr⟩,
    ⟨oneRun,leftRun,bound,nonce,scan⟩,⟨twoRun,rightRun,bound,nonce,scan⟩,?_,released⟩
  refine Prod.ext ?_ (Prod.ext test (Prod.ext events rfl))
  simp only [WireStates.observations]
  rw [← ep.encoder_eq,← common.link,← common.pc]
  exact matchTrace

end Discv5.OnWhoareyou.RISCV64
