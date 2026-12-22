import ImportedProofs.Secp256k1Sign.WhoReplyRunARM64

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

variable {R : ReplyPlan}

theorem AfterSign.transmit (x : AfterSign s i j.val pt keys t)
    (y : AfterSign u k j.val qt keys' v)
    (h : DeliveryInput i j pt keys sig code) (g : DeliveryInput k j qt keys' sig' code)
    (left : ReplyAccess l R s i j pt keys sig code t)
    (right : ReplyAccess l R u k j qt keys' sig' code v)
    (pub : Public i k) (pc : s.pc = u.pc) (sp : s.sp = u.sp) (lr : s.readReg64 .lr = u.readReg64 .lr)
    (one two : Peer (PacketEncode.packetScope (encoder i j.val) i.layout.frame (SendMessage.encoderLoan i.layout code)))
    (tick tick' : Nat) :
    ∃ X Y, ReplyRun l R s i j pt keys sig code t X ∧
      ReplyRun l R u k j qt keys' sig' code v Y ∧
      X.observations l R i j pt keys sig t =
        Y.observations l R k j qt keys' sig' v ∧
      X.sequence.releases Y.sequence l i k j keys keys' code := by
  have first : OfferStart l s i j.val pt keys sig t :=
    ⟨x,h.signed,h.valid,left.point⟩
  have second : OfferStart l u k j.val qt keys' sig' v :=
    ⟨y,g.signed,g.valid,right.point⟩
  obtain ⟨A,B,tr,lp,rp,cost,copy,install⟩ :=
    first.pair second pc sp pub.toSearchPublic
  have a : PutStart l s i j.val pt keys sig (invokeSite l .install A) :=
    ⟨lp.call,lp.kept,lp.offer,left.first lp,left.second lp,left.put lp⟩
  have b : PutStart l u k j.val qt keys' sig' (invokeSite l .install B) :=
    ⟨rp.call,rp.kept,rp.offer,right.first rp,right.second rp,right.put rp⟩
  obtain ⟨X,Y,ran,ran',same,released⟩ :=
    a.transmit b h g (left.next lp) (right.next rp) pub pc sp lr one two tick tick'
  refine ⟨⟨A,tr,X⟩,⟨B,tr,Y⟩,
    ⟨h,lp,cost,ran⟩,⟨g,rp,cost,ran'⟩,?_,released⟩
  simp only [ReplyStates.observations]
  exact Prod.ext copy (Prod.ext (Eq.refl tr) (Prod.ext install same))

end Discv5.OnWhoareyou.ARM64
