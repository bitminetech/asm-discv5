import ImportedProofs.Secp256k1Sign.WhoAnswerRunX86_64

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

variable {K : HandshakePlan} {owner owner' : KeyOwner}

theorem AnswerAccess.complete (left : AnswerAccess l K owner s i j code)
    (right : AnswerAccess l K owner' u k j code)
    (h : Conditions i code) (g : Conditions k code)
    (le re : HandshakeSchedule K)
    (pub : Public i k) (pc : s.rip = u.rip) (sp : s.regs.rsp = u.regs.rsp)
    (one two : Peer (PacketEncode.packetScope (encoder i j.val) i.layout.frame (SendMessage.encoderLoan i.layout code)))
    (tick tick' : Nat) :
    ∃ A B X Y, AnswerRun l K owner s i j code A X ∧
      AnswerRun l K owner' u k j code B Y ∧
      A.observations l s i j X = B.observations l u k j Y ∧
      AnswerReleases l i k j code X Y := by
  cases choice : publicKey (ephemeral i) with
  | none =>
    obtain ⟨a,b,c,d,e,f,xs,ys,zs,run,run',bad,bad',limit,bound,events⟩ :=
      left.entry.invalid_pair right.entry pc sp pub.toControlPublic choice owner.env owner'.env owner.tick owner'.tick
        left.saved right.saved left.ret.back right.ret.back
    let U : KeyStates := ⟨a,b,c,xs,ys,zs⟩
    let V : KeyStates := ⟨d,e,f,xs,ys,zs⟩
    refine ⟨U,V,none,none,⟨left.entry,run,limit,bound,bad⟩,
      ⟨right.entry,run',limit,bound,bad'⟩,?_,True.intro⟩
    simp only [KeyStates.observations,U,V,Option.isSome_none,Option.map_none,Bool.false_eq_true,if_false]
    exact Prod.ext rfl (Prod.ext events rfl)
  | some pt =>
    have found : ∃ qt, publicKey (ephemeral k) = some qt := by
      have drawn := pub.drawn j.val left.entry.wait
      cases otherPoint : publicKey (ephemeral k) with
      | none => simp [choice,otherPoint] at drawn
      | some qt => exact ⟨qt,rfl⟩
    obtain ⟨qt,choice'⟩ := found
    obtain ⟨a,b,c,d,e,f,xs,ys,zs,run,run',limit,bound,site,_⟩ :=
      left.entry.pair right.entry pc sp pub.toControlPublic owner.env owner'.env owner.tick owner'.tick
    let U : KeyStates := ⟨a,b,c,xs,ys,zs⟩
    let V : KeyStates := ⟨d,e,f,xs,ys,zs⟩
    have accepted := run.accept left.entry left.saved choice
    have accepted' := run'.accept right.entry right.saved choice'
    obtain ⟨A,B,X,Y,ran,ran',same,released⟩ :=
      accepted.complete accepted'
        (accepted.intact left.saved) (accepted'.intact right.saved)
        h g (left.next (w := U) run accepted) (right.next (w := V) run' accepted')
        le re pub pc sp one two tick tick'
    refine ⟨U,V,some (pt,A,X),some (qt,B,Y),⟨left.entry,run,limit,bound,ran⟩,
      ⟨right.entry,run',limit,bound,ran'⟩,?_,released⟩
    simp only [KeyStates.observations,U,V,Option.isSome_some,Option.map_some,if_true]
    exact Prod.ext rfl (Prod.ext site (congrArg some same))

end Discv5.OnWhoareyou.X86_64
