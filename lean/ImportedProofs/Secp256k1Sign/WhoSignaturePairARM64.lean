import ImportedProofs.Secp256k1Sign.WhoSignatureRunARM64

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

theorem AfterSign.complete (x : AfterSign s i j.val pt keys t)
    (y : AfterSign u k j.val qt keys' v)
    (h : Conditions i code) (g : Conditions k code)
    (left : SignatureAccess l R s i j pt keys code t)
    (right : SignatureAccess l R u k j qt keys' code v)
    (pub : Public i k) (pc : s.pc = u.pc) (sp : s.sp = u.sp) (lr : s.readReg64 .lr = u.readReg64 .lr)
    (one two : Peer (PacketEncode.packetScope (encoder i j.val) i.layout.frame (SendMessage.encoderLoan i.layout code)))
    (tick tick' : Nat) :
    ∃ X Y, SignatureRun l R s i j pt keys code t X ∧
      SignatureRun l R u k j qt keys' code v Y ∧
      signatureEvents l R i j pt keys t X =
        signatureEvents l R k j qt keys' v Y ∧
      SignatureReleases l i k j keys keys' code X Y := by
  rcases pub.toSigningPublic.outcomes x.wait x.key y.key x.derived with
    ⟨a,b,first,second⟩ | ⟨sig,sig',first,second⟩
  · have stop := x.reject (l := l) first left.ret.restore
    have stop' := y.reject (l := l) second right.ret.restore
    refine ⟨none,none,⟨x,stop⟩,⟨y,stop'⟩,?_,True.intro⟩
    rw [signatureEvents,signatureEvents,stop.trace,stop'.trace,pc,sp,lr]
    rfl
  · obtain ⟨A,B,ran,ran',same,released⟩ :=
      x.transmit y (h.delivery x.wait x.key x.derived first)
        (g.delivery y.wait y.key y.derived second) (left.send first) (right.send second)
        pub pc sp lr one two tick tick'
    refine ⟨some (sig,A),some (sig',B),⟨x,ran⟩,⟨y,ran'⟩,?_,released⟩
    exact Prod.ext rfl (congrArg some same)

end Discv5.OnWhoareyou.ARM64
