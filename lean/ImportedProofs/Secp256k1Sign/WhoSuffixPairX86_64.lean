import ImportedProofs.Secp256k1Sign.WhoSuffixRunX86_64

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

variable {D : DrawPlan}

theorem CounterStart.transmit (x : CounterStart l s i j.val pt keys sig t)
    (y : CounterStart l u k j.val qt keys' sig' v)
    (h : DeliveryInput i j pt keys sig code) (g : DeliveryInput k j qt keys' sig' code)
    (left : SuffixAccess l D s i j pt keys sig code t)
    (right : SuffixAccess l D u k j qt keys' sig' code v)
    (pub : Public i k) (pc : s.rip = u.rip) (sp : s.regs.rsp = u.regs.rsp)
    (one two : Peer (PacketEncode.packetScope (encoder i j.val) i.layout.frame (SendMessage.encoderLoan i.layout code)))
    (tick tick' : Nat) :
    ∃ X Y, SuffixRun l D s i j pt keys sig code t X ∧
      SuffixRun l D u k j qt keys' sig' code v Y ∧
      X.observations l i j pt keys sig =
        Y.observations l k j qt keys' sig' ∧
      X.rest.releases Y.rest l i k j keys keys' code := by
  obtain ⟨A,B,step,run,run',first,second,events⟩ :=
    x.pair y pc sp pub.toSearchPublic
  obtain ⟨sub,le⟩ := left.entry run first
  obtain ⟨sub',re⟩ := right.entry run' second
  have li := first.data
  have ri := second.data
  have a : SampleStart l s i j.val .suffix 376 D.sha D.disp D.wire.auth (invokeSite l .drawTail A) :=
    ⟨first.call,first.kept,sub,le,li.state.generator⟩
  have b : SampleStart l u k j.val .suffix 376 D.sha D.disp D.wire.auth (invokeSite l .drawTail B) :=
    ⟨second.call,second.kept,sub',re,ri.state.generator⟩
  obtain ⟨W,Z,tr,taken,taken'⟩ := a.pair b pc sp pub.toSearchPublic
  have lp : SuffixPath l D s i j pt keys sig t A W step tr := ⟨x,run,first,taken⟩
  have rp : SuffixPath l D u k j qt keys' sig' v B Z step tr := ⟨y,run',second,taken'⟩
  obtain ⟨X,Y,ran,ran',same,released⟩ := (taken.sequence li).transmit (taken'.sequence ri)
    h g (left.next lp) (right.next rp) pub pc sp one two tick tick'
  refine ⟨⟨A,W,step,tr,X⟩,⟨B,Z,step,tr,Y⟩,⟨lp,ran⟩,⟨rp,ran'⟩,?_,released⟩
  simp only [SuffixStates.observations]
  exact Prod.ext (Eq.refl step) (Prod.ext events (Prod.ext (Eq.refl tr) same))

end Discv5.OnWhoareyou.X86_64
