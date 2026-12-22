import ImportedProofs.Secp256k1Sign.WhoAnswerRunRISCV64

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

variable {K : HandshakePlan}

theorem AnswerAccess.complete (left : AnswerAccess r K i j code)
    (right : AnswerAccess d K k j code)
    (h : Conditions i code) (g : Conditions k code)
    (le re : HandshakeSchedule K)
    (pub : Public i k) (common : Common r d)
    (one two : Nat → Option (PeerWrite (translation K.auth.reply.draw.wire.place
      (PacketEncode.packetScope (encoder i j.val) i.layout.frame (SendMessage.encoderLoan i.layout code)).protected
      (PacketEncode.packetScope (encoder i j.val) i.layout.frame (SendMessage.encoderLoan i.layout code)).exclusive) K.auth.reply.draw.wire.place.ordinary))
    (tick tick' : Nat) :
    ∃ A B X Y, AnswerRun r K i j code A X ∧
      AnswerRun d K k j code B Y ∧
      A.observations r K i j X = B.observations d K k j Y ∧
      AnswerReleases K i k j code X Y := by
  cases choice : publicKey (ephemeral i) with
  | none =>
    obtain ⟨trace,out,last,final,out',last',final',run,run',bad,bad',events⟩ :=
      left.entry.invalid_pair right.entry common pub.toControlPublic choice
    let U : KeyStates := ⟨trace,out,last⟩
    let V : KeyStates := ⟨trace,out',last'⟩
    refine ⟨U,V,none,none,⟨left.entry,run,⟨final,bad⟩⟩,
      ⟨right.entry,run',⟨final',bad'⟩⟩,?_,True.intro⟩
    simp only [KeyStates.observations,U,V,Option.isSome_none,Option.map_none,Bool.false_eq_true,if_false]
    exact Prod.ext rfl (Prod.ext events rfl)
  | some pt =>
    have found : ∃ qt, publicKey (ephemeral k) = some qt := by
      have drawn := pub.drawn j.val left.entry.wait
      cases otherPoint : publicKey (ephemeral k) with
      | none => simp [choice,otherPoint] at drawn
      | some qt => exact ⟨qt,rfl⟩
    obtain ⟨qt,choice'⟩ := found
    obtain ⟨trace,out,last,out',last',run,run',_,_⟩ :=
      left.entry.pair right.entry common pub.toControlPublic
    let U : KeyStates := ⟨trace,out,last⟩
    let V : KeyStates := ⟨trace,out',last'⟩
    have accepted := run.accept left.entry choice
    have accepted' := run'.accept right.entry choice'
    obtain ⟨A,B,X,Y,ran,ran',same,released⟩ :=
      accepted.complete accepted'
        h g (left.next (w := U) run accepted) (right.next (w := V) run' accepted')
        le re pub common one two tick tick'
    refine ⟨U,V,some (pt,A,X),some (qt,B,Y),⟨left.entry,run,ran⟩,
      ⟨right.entry,run',ran'⟩,?_,released⟩
    simp only [KeyStates.observations,U,V,Option.isSome_some,Option.map_some,if_true]
    exact Prod.ext rfl (Prod.ext rfl (congrArg some same))

end Discv5.OnWhoareyou.RISCV64
