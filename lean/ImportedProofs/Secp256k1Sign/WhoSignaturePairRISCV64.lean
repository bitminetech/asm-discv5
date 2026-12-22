import ImportedProofs.Secp256k1Sign.WhoSignatureRunRISCV64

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

variable {R : ReplyPlan}

theorem AfterSign.complete (x : AfterSign r.initial i j.val pt keys s)
    (y : AfterSign d.initial k j.val qt keys' t)
    (live : Running r m s) (live' : Running d m' t)
    (h : Conditions i code) (g : Conditions k code)
    (left : SignatureAccess r R i j pt keys code s m)
    (right : SignatureAccess d R k j qt keys' code t m')
    (pub : Public i k) (common : Common r d)
    (one two : Nat → Option (PeerWrite (translation R.draw.wire.place
      (PacketEncode.packetScope (encoder i j.val) i.layout.frame (SendMessage.encoderLoan i.layout code)).protected
      (PacketEncode.packetScope (encoder i j.val) i.layout.frame (SendMessage.encoderLoan i.layout code)).exclusive) R.draw.wire.place.ordinary))
    (tick tick' : Nat) :
    ∃ X Y, SignatureRun r R i j pt keys code s m X ∧
      SignatureRun d R k j qt keys' code t m' Y ∧
      signatureEvents r R i j pt keys s X =
        signatureEvents d R k j qt keys' t Y ∧
      SignatureReleases R i k j keys keys' code X Y := by
  rcases pub.toSigningPublic.outcomes x.wait x.key y.key x.derived with
    ⟨a,b,first,second⟩ | ⟨sig,sig',first,second⟩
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
  · obtain ⟨A,B,ran,ran',same,released⟩ :=
      x.transmit y live live' (h.delivery x.wait x.key x.derived first)
        (g.delivery y.wait y.key y.derived second) (left.send first) (right.send second)
        pub common one two tick tick'
    refine ⟨some (sig,A),some (sig',B),⟨x,live,ran⟩,⟨y,live',ran'⟩,?_,released⟩
    exact Prod.ext rfl (congrArg some same)

end Discv5.OnWhoareyou.RISCV64
