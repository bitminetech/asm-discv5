import ImportedProofs.Secp256k1Sign.WhoInstallRunX86_64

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

variable {owner owner' : SessionFind.X86_64.Authority} {g f g' f' : Copy.X86_64.Grants}

theorem PutStart.transmit (x : PutStart owner g f l s i j.val pt keys sig t)
    (y : PutStart owner' g' f' l u k j.val qt keys' sig' v)
    (h : DeliveryInput i j pt keys sig code) (h' : DeliveryInput k j qt keys' sig' code)
    (left : InstallAccess l D owner g f s i j pt keys sig code t)
    (right : InstallAccess l D owner' g' f' u k j qt keys' sig' code v)
    (pub : Public i k) (pc : s.rip = u.rip) (sp : s.regs.rsp = u.regs.rsp)
    (one two : Peer (PacketEncode.packetScope (encoder i j.val) i.layout.frame (SendMessage.encoderLoan i.layout code)))
    (tick tick' : Nat) :
    ∃ X Y, InstallRun l D owner g f s i j pt keys sig code t X ∧
      InstallRun l D owner' g' f' u k j qt keys' sig' code v Y ∧
      X.observations l i j pt keys sig =
        Y.observations l k j qt keys' sig' ∧
      X.rest.rest.rest.releases Y.rest.rest.rest l i k j keys keys' code := by
  have cache := (h.send pub).toEncoderPublic.cache
  obtain ⟨A,B,tr,run,run',first,second,limit⟩ := x.pair y pc sp cache
  have lp : InstalledPath l D owner g f s i j pt keys sig t A tr := ⟨x,run,first,limit⟩
  have rp : InstalledPath l D owner' g' f' u k j qt keys' sig' v B tr := ⟨y,run',second,limit⟩
  obtain ⟨call,li,kept⟩ := first.iv h.valid x.offer left.ok left.clear
  obtain ⟨call',ri,kept'⟩ := second.iv h'.valid y.offer right.ok right.clear
  have start : SampleStart l s i j.val .iv 319 D.sha D.disp D.wire.auth (invokeSite l .drawIV A) :=
    ⟨call,kept,(left.entry lp).1,(left.entry lp).2,li.state.generator⟩
  have next : SampleStart l u k j.val .iv 319 D.sha D.disp D.wire.auth (invokeSite l .drawIV B) :=
    ⟨call',kept',(right.entry rp).1,(right.entry rp).2,ri.state.generator⟩
  have events := AfterPut.iv_events l first second pc sp cache
  obtain ⟨X,Y,ran,ran',same,released⟩ := start.transmit next li ri h h'
    (left.sender lp) (right.sender rp) pub pc sp one two tick tick'
  refine ⟨⟨A,tr,X⟩,⟨B,tr,Y⟩,⟨lp,ran⟩,⟨rp,ran'⟩,?_,released⟩
  simp only [InstallStates.observations]
  exact Prod.ext (Eq.refl tr) (Prod.ext events same)

end Discv5.OnWhoareyou.X86_64
