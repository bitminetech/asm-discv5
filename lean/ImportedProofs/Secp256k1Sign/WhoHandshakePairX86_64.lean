import ImportedProofs.Secp256k1Sign.WhoHandshakeRunX86_64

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

structure HandshakeSchedule (K : HandshakePlan) where
  sign : SignSchedule K.auth

variable {K : HandshakePlan}

theorem Accepted.complete (x : Accepted l s i j.val pt t)
    (y : Accepted l u k j.val qt v)
    (kept : Intact s i t) (kept' : Intact u k v)
    (h : Conditions i code) (g : Conditions k code)
    (left : HandshakeAccess l K s i j pt code t)
    (right : HandshakeAccess l K u k j qt code v)
    (le re : HandshakeSchedule K)
    (pub : Public i k) (pc : s.rip = u.rip) (sp : s.regs.rsp = u.regs.rsp)
    (one two : Peer (PacketEncode.packetScope (encoder i j.val) i.layout.frame (SendMessage.encoderLoan i.layout code)))
    (tick tick' : Nat) :
    ∃ A B X Y, HandshakeRun l K s i j pt code t A X ∧
      HandshakeRun l K u k j qt code v B Y ∧
      A.observations l i j pt t X =
        B.observations l k j qt v Y ∧
      DerivedReleases l i k j code X Y := by
  obtain ⟨a₁,a₂,b₁,b₂,xs,ys,a,b,cap,lim,events⟩ :=
    x.pair y left.copy right.copy kept kept' pc sp pub.toSearchPublic
  obtain ⟨scope,owner,lc⟩ := left.kdf a
  obtain ⟨other,otherOwner,rc⟩ := right.kdf b
  obtain ⟨log,A,B,run,run',first,second,bound⟩ :=
    a.pair b lc rc pc sp pub.toHandshakePublic left.exit
  have test := (a.copies.derive.events b.copies.derive run run' pc first second pub.toHandshakePublic).1
  let U : KdfStates := ⟨a₁,a₂,xs,ys,log,A⟩
  let V : KdfStates := ⟨b₁,b₂,xs,ys,log,B⟩
  have lp : KdfPath l K s i j pt t U :=
    ⟨a,cap,lim,⟨scope,owner,lc,run⟩,bound,first⟩
  have rp : KdfPath l K u k j qt v V :=
    ⟨b,cap,lim,⟨other,otherOwner,rc,run'⟩,bound,second⟩
  obtain ⟨X,Y,ran,ran',same,released⟩ :=
    lp.result.complete rp.result h g (left.next lp) (right.next rp)
      le.sign re.sign pub pc sp one two tick tick'
  refine ⟨U,V,X,Y,⟨lp,ran⟩,⟨rp,ran'⟩,?_,released⟩
  simp only [KdfStates.observations,U,V]
  exact Prod.ext events (Prod.ext (Eq.refl xs) (Prod.ext (Eq.refl ys)
    (Prod.ext (Eq.refl log) (Prod.ext test same))))

end Discv5.OnWhoareyou.X86_64
