import ImportedProofs.Secp256k1Sign.WhoMessagedARM64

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

variable {P : WirePlan}

theorem AtMessage.transmit (x : AtMessage s i j.val pt keys sig t)
    (y : AtMessage u k j.val qt keys' sig' v)
    (h : DeliveryInput i j pt keys sig code) (g : DeliveryInput k j qt keys' sig' code)
    (left : MessageAccess l P s i j pt keys sig code t)
    (right : MessageAccess l P u k j qt keys' sig' code v)
    (pub : Public i k) (pc : s.pc = u.pc) (sp : s.sp = u.sp) (lr : s.readReg64 .lr = u.readReg64 .lr)
    (one two : Peer (PacketEncode.packetScope (encoder i j.val) i.layout.frame (SendMessage.encoderLoan i.layout code)))
    (tick tick' : Nat) :
    ∃ X Y, Messaged l P s i j pt keys sig code t X ∧
      Messaged l P u k j qt keys' sig' code v Y ∧
      X.observations l P i j pt keys sig t =
        Y.observations l P k j qt keys' sig' v ∧
      RequestsResend.Releases (forResend i).layout (scanLoan i.layout code)
        (RequestsResend.reference i.mem (forResend i).layout (forwarded i keys X.wire.output) (request i j.val))
        (RequestsResend.reference k.mem (forResend k).layout (forwarded k keys' Y.wire.output) (request k j.val))
        (invokeSite l .resend X.wire.delivery.copied).mem (invokeSite l .resend Y.wire.delivery.copied).mem
        X.wire.delivery.scanned.mem Y.wire.delivery.scanned.mem := by
  have pubMsg := (h.send pub).toEncoderPublic.message
  have first : MessageStart l s i j.val pt keys sig t :=
    ⟨x,h.valid,h.pending,left.first,left.second,left.entry⟩
  have second : MessageStart l u k j.val qt keys' sig' v :=
    ⟨y,g.valid,g.pending,right.first,right.second,right.entry⟩
  obtain ⟨A,B,tr,afterA,afterB,bound,observed⟩ := first.pair second pc sp pubMsg
  have lp : MessagePath l P s i j pt keys sig code t A tr := ⟨first,afterA⟩
  have rp : MessagePath l P u k j qt keys' sig' code v B tr := ⟨second,afterB⟩
  have start := afterA.issue h.valid h.pending (left.encode lp)
  have next := afterB.issue g.valid g.pending (right.encode rp)
  have encoded := afterA.events afterB pc sp pub.toSearchPublic (left.encode lp) (right.encode rp)
  obtain ⟨X,Y,ran,ran',same,released⟩ :=
    start.transmit next h g (left.wire lp start) (right.wire rp next) pub pc sp lr
      one two tick tick'
  exact ⟨⟨A,tr,X⟩,⟨B,tr,Y⟩,⟨lp,bound,ran⟩,⟨rp,bound,ran'⟩,
    Prod.ext observed (Prod.ext rfl (Prod.ext encoded same)),released⟩

end Discv5.OnWhoareyou.ARM64
