import ImportedProofs.Secp256k1Sign.WhoAuthRunRISCV64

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

variable {H : AuthPlan}

structure SignSchedule (H : AuthPlan) where
  environment : ∀ c : IDSign.RISCV64.Invocation H.program, c.Environment
  tick : Nat

theorem AfterDerive.authenticate (x : AfterDerive r.initial i j.val pt s)
    (y : AfterDerive d.initial k j.val qt t)
    (live : Running r m s) (live' : Running d m' t)
    (derived : DeriveKeys.reference (derivation i j.val) = some keys)
    (derived' : DeriveKeys.reference (derivation k j.val) = some keys')
    (h : Conditions i code) (g : Conditions k code)
    (left : AuthAccess r H i j pt keys code s m)
    (right : AuthAccess d H k j qt keys' code t m')
    (le re : SignSchedule H)
    (pub : Public i k) (common : Common r d)
    (one two : Nat → Option (PeerWrite (translation H.reply.draw.wire.place
      (PacketEncode.packetScope (encoder i j.val) i.layout.frame (SendMessage.encoderLoan i.layout code)).protected
      (PacketEncode.packetScope (encoder i j.val) i.layout.frame (SendMessage.encoderLoan i.layout code)).exclusive) H.reply.draw.wire.place.ordinary))
    (tick tick' : Nat) :
    ∃ A B X Y, AuthRun r H i j pt keys code s m A X ∧
      AuthRun d H k j qt keys' code t m' B Y ∧
      A.observations r H i j pt keys s X =
        B.observations d H k j qt keys' t Y ∧
      SignatureReleases H.reply i k j keys keys' code X Y := by
  obtain ⟨z,issued,first⟩ := x.sign derived live
  obtain ⟨z',issued',second⟩ := y.sign derived' live'
  obtain ⟨C,eq,window,grant⟩ := left.host z issued
  obtain ⟨E,eq',window',grant'⟩ := right.host z' issued'
  subst z
  subst z'
  have a := first.start (c := C) issued.running window grant
  have b := second.start (c := E) issued'.running window' grant'
  obtain ⟨tr,cost,A,B,F,G,run,run',site,checked,_⟩ :=
    a.pair b common pub.toSigningPublic (le.environment C) (re.environment E) le.tick re.tick
  let U : AuthStates := ⟨tr,cost,B,A⟩
  let V : AuthStates := ⟨tr,cost,G,F⟩
  have lp : AuthPath r H i j pt keys s m U := by
    obtain ⟨_,path⟩ := run.run
    exact ⟨x,derived,live,⟨C,le.environment C,le.tick,issued,run⟩,path.1.budget,run.live,run.result⟩
  have rp : AuthPath d H k j qt keys' t m' V := by
    obtain ⟨_,path⟩ := run'.run
    exact ⟨y,derived',live',⟨E,re.environment E,re.tick,issued',run'⟩,path.1.budget,run'.live,run'.result⟩
  obtain ⟨X,Y,ran,ran',same,released⟩ := lp.result.complete rp.result lp.tested rp.tested h g
    (left.next lp) (right.next rp) pub common one two tick tick'
  refine ⟨U,V,X,Y,⟨lp,ran⟩,⟨rp,ran'⟩,?_,released⟩
  simp only [AuthStates.observations,U,V]
  exact Prod.ext site (Prod.ext rfl (Prod.ext checked same))

end Discv5.OnWhoareyou.RISCV64
