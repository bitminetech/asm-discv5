import ImportedProofs.Secp256k1Sign.WhoRecordRouteRISCV64
import ImportedProofs.Secp256k1Sign.WhoSequenceTraceRISCV64
import ImportedProofs.Secp256k1Sign.WhoMessageTransmitRISCV64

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

variable {P : WirePlan}

structure SequenceAccess (r : Runtime layout ordinary) (P : WirePlan) (c a : PartySpace) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Addr → Prop) (s : CPU) (m : RegisterMachine) : Prop where
  free : ∀ b < 104, ¬held i (frameSP r.initial + BitVec.ofNat 64 b)
  compare : ∀ q ∈ Segment.attach.operands s, q.permitted s.mem = true
  record : ∀ {n}, r.localRun 107 m s .attach n → Running r n (checkRecord s) →
    RecordChoice r.initial i j.val pt keys sig (checkRecord s) →
    RecordAccess r P c a i j pt keys sig code (checkRecord s) n

structure SequenceStates where
  tested : RegisterMachine
  copied : RegisterMachine
  atMessage : CPU
  events : List Copy.RISCV64.Access
  message : MessageStates

structure SequenceRun (r : Runtime layout ordinary) (P : WirePlan) (c a : PartySpace) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Addr → Prop) (s : CPU) (m : RegisterMachine)
    (w : SequenceStates) : Prop where
  start : AtSequence r.initial i j.val pt keys sig s
  live : Running r m s
  tested : r.localRun 107 m s .attach w.tested
  record : RecordPath r P c i j pt keys sig (checkRecord s) w.tested
    w.atMessage w.copied w.events
  message : Messaged r P a i j pt keys sig code w.atMessage w.copied w.message

noncomputable def SequenceStates.observations (w : SequenceStates) (r : Runtime layout ordinary) (P : WirePlan)
    (i : Input) (j : Fin 32) (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (s : CPU) :=
  (wrapperObservations s (block r.link (.test .attach)),
    recordObservations r i (checkRecord s),w.events,
    w.message.observations r P i j pt keys sig w.atMessage)

def SequenceStates.releases (X Y : SequenceStates) (P : WirePlan) (i k : Input)
    (j : Fin 32) (keys keys' : SessionKeys) (code : Addr → Prop) :=
  RequestsResend.Releases (forResend i).layout (scanLoan i.layout code)
    (RequestsResend.reference i.mem (forResend i).layout (forwarded i keys X.message.wire.output) (request i j.val))
    (RequestsResend.reference k.mem (forResend k).layout (forwarded k keys' Y.message.wire.output) (request k j.val))
    (ramView P.place X.message.wire.delivery.resend) (ramView P.place Y.message.wire.delivery.resend) (ramView P.place X.message.wire.delivery.scanned) (ramView P.place Y.message.wire.delivery.scanned)

theorem AtSequence.transmit (x : AtSequence r.initial i j.val pt keys sig s)
    (y : AtSequence d.initial k j.val qt keys' sig' t)
    (live : Running r m s) (live' : Running d m' t)
    (h : DeliveryInput i j pt keys sig code) (g : DeliveryInput k j qt keys' sig' code)
    (left : SequenceAccess r P c a i j pt keys sig code s m)
    (right : SequenceAccess d P e b k j qt keys' sig' code t m')
    (pub : Public i k) (common : Common r d)
    (one two : Nat → Option (PeerWrite (translation P.place
      (PacketEncode.packetScope (encoder i j.val) i.layout.frame (SendMessage.encoderLoan i.layout code)).protected
      (PacketEncode.packetScope (encoder i j.val) i.layout.frame (SendMessage.encoderLoan i.layout code)).exclusive) P.place.ordinary))
    (tick tick' : Nat) :
    ∃ X Y, SequenceRun r P c a i j pt keys sig code s m X ∧
      SequenceRun d P e b k j qt keys' sig' code t m' Y ∧
      X.observations r P i j pt keys sig s =
        Y.observations d P k j qt keys' sig' t ∧
      X.releases Y P i k j keys keys' code := by
  obtain ⟨z,path,liveA,first⟩ := x.compare live left.free left.compare
  obtain ⟨z',path',liveB,second⟩ := y.compare live' right.free right.compare
  have observed := x.events y common pub.toSearchPublic
  obtain ⟨A,B,U,V,tr,lp,rp,events⟩ := first.attach second liveA liveB h g
    (left.record path liveA first) (right.record path' liveB second) pub common
  obtain ⟨X,Y,run,run',same,released⟩ := lp.ready.transmit rp.ready lp.next rp.next h g
    (left.record path liveA first |>.send lp) (right.record path' liveB second |>.send rp) pub common one two tick tick'
  refine ⟨⟨z,U,A,tr,X⟩,⟨z',V,B,tr,Y⟩,
    ⟨x,live,path,lp,run⟩,⟨y,live',path',rp,run'⟩,?_,released⟩
  simp only [SequenceStates.observations]
  exact Prod.ext observed (Prod.ext events (Prod.ext (Eq.refl tr) same))

end Discv5.OnWhoareyou.RISCV64
