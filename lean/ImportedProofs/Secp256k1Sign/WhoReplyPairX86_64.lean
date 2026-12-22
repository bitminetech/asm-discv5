import ImportedProofs.Secp256k1Sign.WhoReplyRunX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView)
open Discv5.Baseline (Address)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Crypto.P256.PointLoad.X86_64 (parentTrace)

set_option maxHeartbeats 4200000
set_option maxRecDepth 46000
attribute [local irreducible] invokeSite PacketEncode.reference IDSign.reference publicKey

variable {l : LinkLayout} {s t u v : Cpu} {i k : Input} {j : Fin 32}
    {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
    {code : Address → Prop} {actual : Nat} {bind : Fin 32 → SendMessage.X86_64.Binding}

open Discv5.PacketEncode.X86_64 (Peer)

variable {R : ReplyPlan}

theorem AfterSign.transmit (x : AfterSign s i j.val pt keys t)
    (y : AfterSign u k j.val qt keys' v)
    (h : DeliveryInput i j pt keys sig code) (g : DeliveryInput k j qt keys' sig' code)
    (left : ReplyAccess l R s i j pt keys sig code t)
    (right : ReplyAccess l R u k j qt keys' sig' code v)
    (pub : Public i k) (pc : s.rip = u.rip) (sp : s.regs.rsp = u.regs.rsp)
    (one two : Peer (PacketEncode.packetScope (encoder i j.val) i.layout.frame (SendMessage.encoderLoan i.layout code)))
    (tick tick' : Nat) :
    ∃ X Y, ReplyRun l R s i j pt keys sig code t X ∧
      ReplyRun l R u k j qt keys' sig' code v Y ∧
      X.observations l i j pt keys sig t =
        Y.observations l k j qt keys' sig' v ∧
      X.sequence.releases Y.sequence l i k j keys keys' code := by
  have first : OfferStart R.draw.wire.copy l s i j.val pt keys sig t :=
    ⟨x,h.signed,h.valid,left.pointPC,left.putPC,left.clear,left.point⟩
  have second : OfferStart R.draw.wire.copy l u k j.val qt keys' sig' v :=
    ⟨y,g.signed,g.valid,right.pointPC,right.putPC,right.clear,right.point⟩
  obtain ⟨A,B,tr,lp,rp,cost,copy,install⟩ :=
    first.pair second pc sp pub.toSearchPublic
  have a : PutStart R.owner R.findCopy R.putCopy l s i j.val pt keys sig (invokeSite l .install A) :=
    ⟨lp.call,lp.kept,lp.offer,left.stack lp,left.put lp⟩
  have b : PutStart R.owner R.findCopy R.putCopy l u k j.val qt keys' sig' (invokeSite l .install B) :=
    ⟨rp.call,rp.kept,rp.offer,right.stack rp,right.put rp⟩
  obtain ⟨X,Y,ran,ran',same,released⟩ :=
    a.transmit b h g (left.next lp) (right.next rp) pub pc sp one two tick tick'
  refine ⟨⟨A,tr,X⟩,⟨B,tr,Y⟩,
    ⟨h,lp,cost,ran⟩,⟨g,rp,cost,ran'⟩,?_,released⟩
  simp only [ReplyStates.observations]
  exact Prod.ext copy (Prod.ext (Eq.refl tr) (Prod.ext install same))

end Discv5.OnWhoareyou.X86_64
