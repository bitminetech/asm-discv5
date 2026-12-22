import ImportedProofs.Secp256k1Sign.WhoSignatureRunX86_64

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

theorem AfterSign.complete (x : AfterSign s i j.val pt keys t)
    (y : AfterSign u k j.val qt keys' v)
    (h : Conditions i code) (g : Conditions k code)
    (left : SignatureAccess l R s i j pt keys code t)
    (right : SignatureAccess l R u k j qt keys' code v)
    (pub : Public i k) (pc : s.rip = u.rip) (sp : s.regs.rsp = u.regs.rsp)
    (one two : Peer (PacketEncode.packetScope (encoder i j.val) i.layout.frame (SendMessage.encoderLoan i.layout code)))
    (tick tick' : Nat) :
    ∃ X Y, SignatureRun l R s i j pt keys code t X ∧
      SignatureRun l R u k j qt keys' code v Y ∧
      signatureEvents l i j pt keys t X =
        signatureEvents l k j qt keys' v Y ∧
      SignatureReleases l i k j keys keys' code X Y := by
  rcases pub.toSigningPublic.outcomes x.wait x.key y.key x.derived with
    ⟨a,b,first,second⟩ | ⟨sig,sig',first,second⟩
  · have stop := x.reject (l := l) first left.ret.live left.ret.back
    have stop' := y.reject (l := l) second right.ret.live right.ret.back
    refine ⟨none,none,⟨x,stop⟩,⟨y,stop'⟩,?_,True.intro⟩
    rw [signatureEvents,signatureEvents,stop.trace,stop'.trace,badExit,badExit,pc,sp]
    rfl
  · obtain ⟨A,B,ran,ran',same,released⟩ :=
      x.transmit y (h.delivery x.wait x.key x.derived first)
        (g.delivery y.wait y.key y.derived second) (left.send first) (right.send second)
        pub pc sp one two tick tick'
    refine ⟨some (sig,A),some (sig',B),⟨x,ran⟩,⟨y,ran'⟩,?_,released⟩
    exact Prod.ext rfl (congrArg some same)

end Discv5.OnWhoareyou.X86_64
