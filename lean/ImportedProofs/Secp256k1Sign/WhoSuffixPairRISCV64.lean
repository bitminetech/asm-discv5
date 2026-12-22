import ImportedProofs.Secp256k1Sign.WhoSuffixRunRISCV64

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

variable {D : DrawPlan}

theorem CounterStart.transmit (x : CounterStart r D.wire.place D.counter i j.val pt keys sig s m)
    (y : CounterStart d D.wire.place D.counter k j.val qt keys' sig' t m')
    (h : DeliveryInput i j pt keys sig code) (g : DeliveryInput k j qt keys' sig' code)
    (left : SuffixAccess r D i j pt keys sig code s m)
    (right : SuffixAccess d D k j qt keys' sig' code t m')
    (pub : Public i k) (common : Common r d)
    (one two : Nat → Option (PeerWrite (translation D.wire.place
      (PacketEncode.packetScope (encoder i j.val) i.layout.frame (SendMessage.encoderLoan i.layout code)).protected
      (PacketEncode.packetScope (encoder i j.val) i.layout.frame (SendMessage.encoderLoan i.layout code)).exclusive) D.wire.place.ordinary))
    (tick tick' : Nat) :
    ∃ X Y, SuffixRun r D i j pt keys sig code s m X ∧
      SuffixRun d D k j qt keys' sig' code t m' Y ∧
      X.observations r D i j pt keys sig s =
        Y.observations d D k j qt keys' sig' t ∧
      X.rest.releases Y.rest D.wire i k j keys keys' code := by
  obtain ⟨A,B,U,V,step,run,run',first,second,events⟩ :=
    x.pair y common pub.toSearchPublic
  have le := left.entry run first
  have re := right.entry run' second
  have li := suffix_ready first.data h.space.valid le
  have ri := suffix_ready second.data g.space.valid re
  have a : SampleStart r D.wire.place D.tailArea D.image i j.val .suffix 336
    (sampleEntry r.link r.initial (projection layout A s) .suffix) U :=
    ⟨first.issued.running,first.call,first.kept,left.free,left.space,left.maps,le,li.state.generator⟩
  have b : SampleStart d D.wire.place D.tailArea D.image k j.val .suffix 336
    (sampleEntry d.link d.initial (projection other B t) .suffix) V :=
    ⟨second.issued.running,second.call,second.kept,right.free,right.space,right.maps,re,ri.state.generator⟩
  obtain ⟨W,Z,tr,taken,taken',ticks⟩ := a.pair b common pub.toSearchPublic
  have lp : SuffixPath r D i j pt keys sig s m A U W step tr := ⟨x,run,first,taken⟩
  have rp : SuffixPath d D k j qt keys' sig' t m' B V Z step tr := ⟨y,run',second,taken'⟩
  obtain ⟨X,Y,ran,ran',same,released⟩ := (taken.sequence li).transmit (taken'.sequence ri)
    taken.live taken'.live h g (left.next lp) (right.next rp) pub common one two tick tick'
  refine ⟨⟨A,U,W,step,tr,X⟩,⟨B,V,Z,step,tr,Y⟩,⟨lp,ran⟩,⟨rp,ran'⟩,?_,released⟩
  simp only [SuffixStates.observations]
  exact Prod.ext (Eq.refl step) (Prod.ext events (Prod.ext ticks (Prod.ext (Eq.refl tr) same)))

end Discv5.OnWhoareyou.RISCV64
