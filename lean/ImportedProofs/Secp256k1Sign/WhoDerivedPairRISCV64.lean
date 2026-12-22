import ImportedProofs.Secp256k1Sign.WhoDerivedRunRISCV64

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

theorem AfterDerive.complete (x : AfterDerive r.initial i j.val pt s)
    (y : AfterDerive d.initial k j.val qt t)
    (live : Running r m s) (live' : Running d m' t)
    (h : Conditions i code) (g : Conditions k code)
    (left : DerivedAccess r H i j pt code s m)
    (right : DerivedAccess d H k j qt code t m')
    (le re : SignSchedule H)
    (pub : Public i k) (common : Common r d)
    (one two : Nat → Option (PeerWrite (translation H.reply.draw.wire.place
      (PacketEncode.packetScope (encoder i j.val) i.layout.frame (SendMessage.encoderLoan i.layout code)).protected
      (PacketEncode.packetScope (encoder i j.val) i.layout.frame (SendMessage.encoderLoan i.layout code)).exclusive) H.reply.draw.wire.place.ordinary))
    (tick tick' : Nat) :
    ∃ X Y, DerivedRun r H i j pt code s m X ∧
      DerivedRun d H k j qt code t m' Y ∧
      derivedEvents r H i j pt s X =
        derivedEvents d H k j qt t Y ∧
      DerivedReleases H i k j code X Y := by
  have status := pub.derived j.val x.wait (by rw [x.key]; rfl)
  cases first : DeriveKeys.reference (derivation i j.val) <;>
    cases second : DeriveKeys.reference (derivation k j.val) <;>
    try solve | simp [first,second] at status
  · obtain ⟨n,stop⟩ := x.reject first live left.ret.restore left.ret.even
    obtain ⟨n',stop'⟩ := y.reject second live' right.ret.restore right.ret.even
    refine ⟨none,none,⟨x,live,⟨n,stop⟩⟩,⟨y,live',⟨n',stop'⟩⟩,?_,True.intro⟩
    have exit : wrapperObservations s (block r.link .exit) =
        wrapperObservations t (block d.link .exit) := by
      rw [common.link]
      apply Segment.public .exit d.link
      · rw [stop.position,stop'.position,common.pc]
      · change s.reg 2 = t.reg 2
        rw [x.active.stack,y.active.stack,frameSP,frameSP,common.stack]
    exact Prod.ext (congrArg some exit) rfl
  · rename_i keys keys'
    obtain ⟨A,B,X,Y,ran,ran',same,released⟩ :=
      x.authenticate y live live' first second h g (left.sign first) (right.sign second)
        le re pub common one two tick tick'
    refine ⟨some (keys,A,X),some (keys',B,Y),⟨x,live,ran⟩,⟨y,live',ran'⟩,?_,released⟩
    exact Prod.ext rfl (congrArg some same)

end Discv5.OnWhoareyou.RISCV64
