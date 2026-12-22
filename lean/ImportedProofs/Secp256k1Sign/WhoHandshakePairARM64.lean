import ImportedProofs.Secp256k1Sign.WhoHandshakeRunARM64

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

structure HandshakeSchedule where
  sign : SignSchedule

variable {K : HandshakePlan}

theorem Accepted.complete (x : Accepted l s i j.val pt t)
    (y : Accepted l u k j.val qt v)
    (kept : Intact s i t) (kept' : Intact u k v)
    (h : Conditions i code) (g : Conditions k code)
    (left : HandshakeAccess l K s i j pt code t)
    (right : HandshakeAccess l K u k j qt code v)
    (le re : HandshakeSchedule)
    (pub : Public i k) (pc : s.pc = u.pc) (sp : s.sp = u.sp) (lr : s.readReg64 .lr = u.readReg64 .lr)
    (one two : Peer (PacketEncode.packetScope (encoder i j.val) i.layout.frame (SendMessage.encoderLoan i.layout code)))
    (tick tick' : Nat) :
    ∃ A B X Y, HandshakeRun l K s i j pt code t A X ∧
      HandshakeRun l K u k j qt code v B Y ∧
      A.observations l K i j pt t X =
        B.observations l K k j qt v Y ∧
      DerivedReleases l i k j code X Y := by
  obtain ⟨a₁,a₂,b₁,b₂,xs,ys,a,b,cap,lim,events⟩ :=
    x.pair y left.copy right.copy kept kept' pc sp pub.toSearchPublic
  obtain ⟨scope,lc⟩ := left.kdf a
  obtain ⟨other,rc⟩ := right.kdf b
  obtain ⟨log,A,B,run,run',first,second,bound⟩ :=
    a.pair b lc rc pc sp pub.toHandshakePublic
  have test := (a.copies.derive.events b.copies.derive run run' pc sp first second pub.toHandshakePublic).1
  let U : KdfStates := ⟨a₁,a₂,xs,ys,log,A⟩
  let V : KdfStates := ⟨b₁,b₂,xs,ys,log,B⟩
  have lp : KdfPath l K s i j pt t U :=
    ⟨a,cap,lim,⟨scope,lc,run⟩,bound,first⟩
  have rp : KdfPath l K u k j qt v V :=
    ⟨b,cap,lim,⟨other,rc,run'⟩,bound,second⟩
  obtain ⟨X,Y,ran,ran',same,released⟩ :=
    lp.result.complete rp.result h g (left.next lp) (right.next rp)
      le.sign re.sign pub pc sp lr one two tick tick'
  refine ⟨U,V,X,Y,⟨lp,ran⟩,⟨rp,ran'⟩,?_,released⟩
  simp only [KdfStates.observations,U,V]
  exact Prod.ext events (Prod.ext (Eq.refl xs) (Prod.ext (Eq.refl ys)
    (Prod.ext (Eq.refl log) (Prod.ext test same))))

end Discv5.OnWhoareyou.ARM64
