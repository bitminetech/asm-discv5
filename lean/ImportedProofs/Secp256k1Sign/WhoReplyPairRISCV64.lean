import ImportedProofs.Secp256k1Sign.WhoReplyRunRISCV64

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

variable {R : ReplyPlan}

theorem AfterSign.transmit (x : AfterSign r.initial i j.val pt keys s)
    (y : AfterSign d.initial k j.val qt keys' t)
    (live : Running r m s) (live' : Running d m' t)
    (h : DeliveryInput i j pt keys sig code) (g : DeliveryInput k j qt keys' sig' code)
    (left : ReplyAccess r R i j pt keys sig code s m)
    (right : ReplyAccess d R k j qt keys' sig' code t m')
    (pub : Public i k) (common : Common r d)
    (one two : Nat → Option (PeerWrite (translation R.draw.wire.place
      (PacketEncode.packetScope (encoder i j.val) i.layout.frame (SendMessage.encoderLoan i.layout code)).protected
      (PacketEncode.packetScope (encoder i j.val) i.layout.frame (SendMessage.encoderLoan i.layout code)).exclusive) R.draw.wire.place.ordinary))
    (tick tick' : Nat) :
    ∃ X Y, ReplyRun r R i j pt keys sig code s m X ∧
      ReplyRun d R k j qt keys' sig' code t m' Y ∧
      X.observations r R i j pt keys sig s =
        Y.observations d R k j qt keys' sig' t ∧
      X.sequence.releases Y.sequence R.draw.wire i k j keys keys' code := by
  obtain ⟨z,first⟩ := x.offer live h.valid h.signed
  obtain ⟨z',second⟩ := y.offer live' g.valid g.signed
  obtain ⟨A,B,U,V,tr,lp,rp,cost,copy,install⟩ :=
    first.pair second (left.point first) (right.point second) common pub.toSearchPublic
  have a := lp.start_put (left.put lp)
  have b := rp.start_put (right.put rp)
  obtain ⟨X,Y,ran,ran',same,released⟩ :=
    a.transmit b h g (left.next lp) (right.next rp) pub common one two tick tick'
  refine ⟨⟨z,U,A,tr,X⟩,⟨z',V,B,tr,Y⟩,
    ⟨h,live,left.point first,lp,cost,ran⟩,⟨g,live',right.point second,rp,cost,ran'⟩,?_,released⟩
  simp only [ReplyStates.observations]
  exact Prod.ext copy (Prod.ext (Eq.refl tr) (Prod.ext install same))

end Discv5.OnWhoareyou.RISCV64
