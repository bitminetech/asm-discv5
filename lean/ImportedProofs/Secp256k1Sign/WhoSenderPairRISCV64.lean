import ImportedProofs.Secp256k1Sign.WhoSenderRunRISCV64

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

variable {D : DrawPlan}

theorem SenderAccess.counter_start {y z w n : RegisterMachine} {tr es}
    (h : SenderAccess r D a i j pt keys sig code s m)
    (p : SenderPath r D a i j pt keys sig s m y z w n tr es) :
    CounterStart r D.wire.place D.counter i j.val pt keys sig (counterEntry r.link r.initial (senderResult r D.wire.place a (projection layout y s) w)) n := by
  have g := h.store p
  exact ⟨p.sent.issued.running,p.sent.call,p.sent.data,p.sent.kept,g.map,g.ram,g.visible,g.unique,g.clear,g.entry⟩

theorem SampleStart.transmit (x : SampleStart r D.wire.place D.ivArea D.image i j.val .iv 296 s m)
    (y : SampleStart d D.wire.place D.ivArea D.image k j.val .iv 296 t m')
    (li : ReadyIV i pt keys sig (ramView D.wire.place m))
    (ri : ReadyIV k qt keys' sig' (ramView D.wire.place m'))
    (h : DeliveryInput i j pt keys sig code) (g : DeliveryInput k j qt keys' sig' code)
    (left : SenderAccess r D a i j pt keys sig code s m)
    (right : SenderAccess d D b k j qt keys' sig' code t m')
    (pub : Public i k) (common : Common r d)
    (one two : Nat → Option (PeerWrite (translation D.wire.place
      (PacketEncode.packetScope (encoder i j.val) i.layout.frame (SendMessage.encoderLoan i.layout code)).protected
      (PacketEncode.packetScope (encoder i j.val) i.layout.frame (SendMessage.encoderLoan i.layout code)).exclusive) D.wire.place.ordinary))
    (tick tick' : Nat) :
    ∃ X Y, SenderRun r D a i j pt keys sig code s m X ∧
      SenderRun d D b k j qt keys' sig' code t m' Y ∧
      X.observations r D a i j pt keys sig s =
        Y.observations d D b k j qt keys' sig' t ∧
      X.rest.rest.releases Y.rest.rest D.wire i k j keys keys' code := by
  obtain ⟨A,B,tr,draw,draw',ticks⟩ := x.pair y common pub.toSearchPublic
  obtain ⟨U,first⟩ := draw.sender h.valid li
  obtain ⟨V,second⟩ := draw'.sender g.valid ri
  have le := left.entry draw first
  have re := right.entry draw' second
  obtain ⟨W,Z,C,E,es,sent,sent',lim,copy,store⟩ :=
    first.pair second le re common pub.toSearchPublic
  have lp : SenderPath r D a i j pt keys sig s m A U W C tr es :=
    ⟨draw,li,first,le,sent,lim⟩
  have rp : SenderPath d D b k j qt keys' sig' t m' B V Z E tr es :=
    ⟨draw',ri,second,re,sent',lim⟩
  obtain ⟨X,Y,ran,ran',same,released⟩ :=
    (left.counter_start lp).transmit (right.counter_start rp) h g (left.next lp) (right.next rp)
      pub common one two tick tick'
  refine ⟨⟨A,U,C,W,tr,es,X⟩,⟨B,V,E,Z,tr,es,Y⟩,⟨lp,ran⟩,⟨rp,ran'⟩,?_,released⟩
  simp only [SenderStates.observations]
  exact Prod.ext ticks (Prod.ext (Eq.refl tr) (Prod.ext copy (Prod.ext (Eq.refl es) (Prod.ext store same))))

end Discv5.OnWhoareyou.RISCV64
