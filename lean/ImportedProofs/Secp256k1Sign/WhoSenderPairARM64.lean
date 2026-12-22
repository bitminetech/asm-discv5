import ImportedProofs.Secp256k1Sign.WhoSenderRunARM64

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

variable {D : DrawPlan}

theorem SenderAccess.counter_start {y w : State} {tr es}
    (h : SenderAccess l D s i j pt keys sig code t)
    (p : SenderPath l D s i j pt keys sig t y w tr es) :
    CounterStart l s i j.val pt keys sig (invokeSite l .storeCounter w) := by
  exact ⟨p.sent.call,p.sent.data,p.sent.kept,h.store p⟩

theorem SampleStart.transmit (x : SampleStart l s i j.val .iv 312 D.sha D.copy D.calls t)
    (y : SampleStart l u k j.val .iv 312 D.sha D.copy D.calls v)
    (li : ReadyIV i pt keys sig t.mem)
    (ri : ReadyIV k qt keys' sig' v.mem)
    (h : DeliveryInput i j pt keys sig code) (g : DeliveryInput k j qt keys' sig' code)
    (left : SenderAccess l D s i j pt keys sig code t)
    (right : SenderAccess l D u k j qt keys' sig' code v)
    (pub : Public i k) (pc : s.pc = u.pc) (sp : s.sp = u.sp) (lr : s.readReg64 .lr = u.readReg64 .lr)
    (one two : Peer (PacketEncode.packetScope (encoder i j.val) i.layout.frame (SendMessage.encoderLoan i.layout code)))
    (tick tick' : Nat) :
    ∃ X Y, SenderRun l D s i j pt keys sig code t X ∧
      SenderRun l D u k j qt keys' sig' code v Y ∧
      X.observations l D i j pt keys sig =
        Y.observations l D k j qt keys' sig' ∧
      X.rest.rest.releases Y.rest.rest l i k j keys keys' code := by
  obtain ⟨A,B,tr,draw,draw'⟩ := x.pair y pc sp pub.toSearchPublic
  have first : SenderStart D.sha D.copy D.calls l s i j.val pt keys sig t A tr :=
    ⟨draw,li,h.valid,left.entry draw⟩
  have second : SenderStart D.sha D.copy D.calls l u k j.val qt keys' sig' v B tr :=
    ⟨draw',ri,g.valid,right.entry draw'⟩
  obtain ⟨W,Z,es,sent,sent',lim,copy,store⟩ :=
    first.pair second pc sp pub.toSearchPublic
  have lp : SenderPath l D s i j pt keys sig t A W tr es :=
    ⟨draw,li,first,sent,lim⟩
  have rp : SenderPath l D u k j qt keys' sig' v B Z tr es :=
    ⟨draw',ri,second,sent',lim⟩
  obtain ⟨X,Y,ran,ran',same,released⟩ :=
    (left.counter_start lp).transmit (right.counter_start rp) h g (left.next lp) (right.next rp)
      pub pc sp lr one two tick tick'
  refine ⟨⟨A,W,tr,es,X⟩,⟨B,Z,tr,es,Y⟩,⟨lp,ran⟩,⟨rp,ran'⟩,?_,released⟩
  simp only [SenderStates.observations]
  exact Prod.ext (Eq.refl tr) (Prod.ext copy (Prod.ext (Eq.refl es) (Prod.ext store same)))

end Discv5.OnWhoareyou.ARM64
