import ImportedProofs.Secp256k1Sign.WhoJourneyARM64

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

variable {K : HandshakePlan}

theorem Resources.pair (left : Resources l K s i code)
    (right : Resources l K u k code)
    (le re : CallSchedule)
    (pub : Public i k) (pc : s.pc = u.pc) (sp : s.sp = u.sp) (lr : s.readReg64 .lr = u.readReg64 .lr) :
    ∃ X Y, Performed l K s i code X ∧ Performed l K u k code Y ∧
      X.observations l K s i = Y.observations l K u k ∧
      X.releases Y l i k code := by
  obtain ⟨routeEq,callEq⟩ := pub.toControlPublic.schedule
  cases skip : waiting i with
  | none =>
    obtain ⟨a,b,xs,first,second,bound,events⟩ :=
      left.opening.ignored_pair right.opening pc sp pub.toSearchPublic skip left.ret.restore right.ret.restore lr
    refine ⟨.idle ⟨a,xs⟩,.idle ⟨b,xs⟩,⟨first,bound⟩,⟨second,bound⟩,?_,True.intro⟩
    simp only [Journey.observations,Journey.early,Journey.active,Option.map_some,Option.map_none]
    rw [routeEq,callEq,events]
  | some n =>
    let j : Fin 32 := ⟨n,waiting_bound skip⟩
    have also := pub.toSearchPublic.waiting_eq.symm.trans skip
    let scope := PacketEncode.packetScope (encoder i j.val) i.layout.frame (SendMessage.encoderLoan i.layout code)
    obtain ⟨A,B,X,Y,first,second,events,released⟩ :=
      (left.active j skip).complete (right.active j also) left.input right.input
        le.handshake re.handshake pub pc sp lr (le.packet scope) (re.packet scope) le.tick re.tick
    refine ⟨.answer j A X,.answer j B Y,first,second,?_,⟨rfl,released⟩⟩
    simp only [Journey.observations,Journey.early,Journey.active,Option.map_some,Option.map_none]
    rw [routeEq,callEq,events]

theorem Resources.run (h : Resources l K s i code) (env : CallSchedule) :
    ∃ X, Performed l K s i code X := by
  obtain ⟨X,_,run,_⟩ := h.pair h env env (Public.refl i) rfl rfl rfl
  exact ⟨X,run⟩

end Discv5.OnWhoareyou.ARM64
