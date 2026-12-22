import ImportedProofs.Secp256k1Sign.WhoWireARM64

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

theorem AtEncoder.transmit (a : AtEncoder l s i j.val pt keys sig t)
    (b : AtEncoder l u k j.val qt keys' sig' v)
    (h : DeliveryInput i j pt keys sig code) (g : DeliveryInput k j qt keys' sig' code)
    (left : WireAccess l P s i j pt keys sig code t)
    (right : WireAccess l P u k j qt keys' sig' code v)
    (pub : Public i k) (pc : s.pc = u.pc) (sp : s.sp = u.sp) (lr : s.readReg64 .lr = u.readReg64 .lr)
    (one two : Peer (PacketEncode.packetScope (encoder i j.val) i.layout.frame (SendMessage.encoderLoan i.layout code)))
    (tick tick' : Nat) :
    ∃ X Y, Transmitted l P s i j pt keys sig code t X ∧
      Transmitted l P u k j qt keys' sig' code v Y ∧
      X.observations l P i j pt keys sig t =
        Y.observations l P k j qt keys' sig' v ∧
      RequestsResend.Releases (forResend i).layout (scanLoan i.layout code)
        (RequestsResend.reference i.mem (forResend i).layout (forwarded i keys X.output) (request i j.val))
        (RequestsResend.reference k.mem (forResend k).layout (forwarded k keys' Y.output) (request k j.val))
        (invokeSite l .resend X.delivery.copied).mem (invokeSite l .resend Y.delivery.copied).mem
        X.delivery.scanned.mem Y.delivery.scanned.mem := by
  have ep := (h.send pub).toEncoderPublic
  obtain ⟨xs,ys,U,V,ran,ran',first,second,lim,lim',matchTrace,test⟩ :=
    a.pair b h.valid g.valid h.pending g.pending pc sp ep left.ret.arch
      left.ret.top P.children P.calls one two tick tick' left.rights right.rights
  have oneRun : EncodedPacket l P s i j pt keys sig code t xs U :=
    ⟨a,left.rights,⟨one,tick,ran⟩,lim,first⟩
  have twoRun : EncodedPacket l P u k j qt keys' sig' code v ys V := by
    refine ⟨b,right.rights,?_,?_,second⟩
    · rw [← ep.encoder_eq,← ep.layout]
      exact ⟨two,tick',ran'⟩
    · rw [← ep.encoder_eq]
      exact lim'
  obtain ⟨out,out',A,B,tr,leftRun,rightRun,events,bound,nonce,scan,released⟩ :=
    first.deliver second h g (left.deliver oneRun) (right.deliver twoRun) pub pc sp lr
  have same := leftRun.issued.call.same rightRun.issued.call leftRun.issued.args rightRun.issued.args
    h.valid g.valid h.pending g.pending leftRun.issued.reference rightRun.issued.reference pc sp (h.send pub)
  have len := same.2.2.2.2.1
  have bound' : tr.queue.length ≤ SendPacket.ARM64.executionBound (invokeSite l .send (afterEncoding l V)) := by
    unfold SendPacket.ARM64.executionBound at bound ⊢
    rw [← len]
    exact bound
  refine ⟨⟨xs,U,out,A,tr⟩,⟨ys,V,out',B,tr⟩,
    ⟨oneRun,leftRun,bound,nonce,scan⟩,⟨twoRun,rightRun,bound',nonce,scan⟩,?_,released⟩
  refine Prod.ext ?_ (Prod.ext test (Prod.ext events rfl))
  simp only [WireStates.observations]
  rw [← ep.encoder_eq]
  exact matchTrace

end Discv5.OnWhoareyou.ARM64
