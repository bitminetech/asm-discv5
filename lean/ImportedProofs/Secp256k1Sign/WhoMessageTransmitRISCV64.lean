import ImportedProofs.Secp256k1Sign.WhoMessagedRISCV64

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

theorem AtMessage.transmit (x : AtMessage r.initial i j.val pt keys sig s)
    (y : AtMessage d.initial k j.val qt keys' sig' t)
    (live : Running r m s) (live' : Running d m' t)
    (h : DeliveryInput i j pt keys sig code) (g : DeliveryInput k j qt keys' sig' code)
    (left : MessageAccess r P a i j pt keys sig code s m)
    (right : MessageAccess d P b k j qt keys' sig' code t m')
    (pub : Public i k) (common : Common r d)
    (one two : Nat → Option (PeerWrite (translation P.place
      (PacketEncode.packetScope (encoder i j.val) i.layout.frame (SendMessage.encoderLoan i.layout code)).protected
      (PacketEncode.packetScope (encoder i j.val) i.layout.frame (SendMessage.encoderLoan i.layout code)).exclusive) P.place.ordinary))
    (tick tick' : Nat) :
    ∃ X Y, Messaged r P a i j pt keys sig code s m X ∧
      Messaged d P b k j qt keys' sig' code t m' Y ∧
      X.observations r P i j pt keys sig s =
        Y.observations d P k j qt keys' sig' t ∧
      RequestsResend.Releases (forResend i).layout (scanLoan i.layout code)
        (RequestsResend.reference i.mem (forResend i).layout (forwarded i keys X.wire.output) (request i j.val))
        (RequestsResend.reference k.mem (forResend k).layout (forwarded k keys' Y.wire.output) (request k j.val))
        (ramView P.place X.wire.delivery.resend) (ramView P.place Y.wire.delivery.resend) (ramView P.place X.wire.delivery.scanned) (ramView P.place Y.wire.delivery.scanned) := by
  have pubMsg := (h.send pub).toEncoderPublic.message
  obtain ⟨z,issued,enter⟩ := x.issue live h.valid h.pending (p := P.place) (a := a)
  obtain ⟨z',issued',enter'⟩ := y.issue live' g.valid g.pending (p := P.place) (a := b)
  have first := enter (left.rights z issued)
  have second := enter' (right.rights z' issued')
  obtain ⟨A,B,tr,run,run',afterA,afterB,bound⟩ := first.pair second common pubMsg
  have lp : MessagePath r P a i j pt keys sig code s m z A tr := ⟨issued,first,run,afterA⟩
  have rp : MessagePath d P b k j qt keys' sig' code t m' z' B tr := ⟨issued',second,run',afterB⟩
  obtain ⟨U,start⟩ := afterA.issue left.free (left.encode lp)
  obtain ⟨V,next⟩ := afterB.issue right.free (right.encode rp)
  have observed := plain_message.events common (s := s) (t := t) (by rw [x.pc,y.pc,common.pc])
  have encoded := start.events next common pub.toSearchPublic
  obtain ⟨X,Y,ran,ran',same,released⟩ :=
    start.transmit next h g (left.wire lp start) (right.wire rp next) pub common
      one two tick tick'
  refine ⟨⟨z,U,A,tr,X⟩,⟨z',V,B,tr,Y⟩,⟨lp,bound,ran⟩,⟨rp,bound,ran'⟩,?_,released⟩
  simp only [MessageStates.observations]
  exact Prod.ext observed (Prod.ext (Eq.refl tr) (Prod.ext encoded same))

end Discv5.OnWhoareyou.RISCV64
