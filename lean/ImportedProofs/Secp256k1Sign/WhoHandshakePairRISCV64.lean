import ImportedProofs.Secp256k1Sign.WhoHandshakeRunRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RecordChange.RISCV64 (projection)
open Discv5.RecordBuild.RISCV64 (wrapperObservations)
open Discv5.PacketEncode.RISCV64 (ramView)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

set_option maxRecDepth 54000
set_option maxHeartbeats 5300000
attribute [local irreducible] PacketEncode.reference IDSign.reference publicKey

variable {layout other : TranslatedMemory} {ordinary memory : Addr → Prop}
    {r : Runtime layout ordinary} {d : Runtime other memory} {p : Placement}
    {m n m' n' : RegisterMachine} {s t : CPU} {i k : Input} {j : Fin 32}
    {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
    {code : Addr → Prop} {actual : Nat} {bind : Fin 32 → SendMessage.RISCV64.Binding}
    {a b c e : PartySpace}

open Discv5.PacketEncode.RISCV64 (translation)
open Discv5.Reseed.RISCV64 (PeerWrite)

structure HandshakeSchedule (K : HandshakePlan) where
  sign : SignSchedule K.auth
  environment : ∀ c : DeriveKeys.RISCV64.Invocation K.kdf, c.Environment
  tick : Nat

variable {K : HandshakePlan}

theorem Accepted.complete (x : Accepted r i j.val pt m s)
    (y : Accepted d k j.val qt m' t)
    (h : Conditions i code) (g : Conditions k code)
    (left : HandshakeAccess r K i j pt code s m)
    (right : HandshakeAccess d K k j qt code t m')
    (le re : HandshakeSchedule K)
    (pub : Public i k) (common : Common r d)
    (one two : Nat → Option (PeerWrite (translation K.auth.reply.draw.wire.place
      (PacketEncode.packetScope (encoder i j.val) i.layout.frame (SendMessage.encoderLoan i.layout code)).protected
      (PacketEncode.packetScope (encoder i j.val) i.layout.frame (SendMessage.encoderLoan i.layout code)).exclusive) K.auth.reply.draw.wire.place.ordinary))
    (tick tick' : Nat) :
    ∃ A B X Y, HandshakeRun r K i j pt code s m A X ∧
      HandshakeRun d K k j qt code t m' B Y ∧
      A.observations r K i j pt s X =
        B.observations d K k j qt t Y ∧
      DerivedReleases K.auth i k j code X Y := by
  obtain ⟨a₁,a₂,a₃,a₄,a₅,b₁,b₂,b₃,b₄,b₅,xs,ys,a,b,cap,lim,events⟩ :=
    x.pair y left.copy right.copy common pub.toSearchPublic
  obtain ⟨c,lc⟩ := left.kdf a
  obtain ⟨e,rc⟩ := right.kdf b
  have first := a.start lc left.free
  have second := b.start rc right.free
  obtain ⟨log,A,B,C,D,run,run',bound,test,_⟩ :=
    first.pair second common pub.toHandshakePublic (le.environment c) (re.environment e) le.tick re.tick
  let U : KdfStates := ⟨a₁,a₃,a₅,a₂,a₄,xs,ys,log,A,B⟩
  let V : KdfStates := ⟨b₁,b₃,b₅,b₂,b₄,xs,ys,log,C,D⟩
  have lp : KdfPath r K i j pt s m U :=
    ⟨a,cap,lim,⟨c,le.environment c,le.tick,lc,run⟩,bound,run.live,run.result⟩
  have rp : KdfPath d K k j qt t m' V :=
    ⟨b,cap,lim,⟨e,re.environment e,re.tick,rc,run'⟩,bound,run'.live,run'.result⟩
  obtain ⟨X,Y,ran,ran',same,released⟩ :=
    lp.result.complete rp.result lp.live rp.live h g (left.next lp) (right.next rp)
      le.sign re.sign pub common one two tick tick'
  refine ⟨U,V,X,Y,⟨lp,ran⟩,⟨rp,ran'⟩,?_,released⟩
  simp only [KdfStates.observations,U,V]
  exact Prod.ext events (Prod.ext (Eq.refl xs) (Prod.ext (Eq.refl ys)
    (Prod.ext (Eq.refl log) (Prod.ext test same))))

end Discv5.OnWhoareyou.RISCV64
