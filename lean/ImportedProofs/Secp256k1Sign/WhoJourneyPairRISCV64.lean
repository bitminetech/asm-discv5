import ImportedProofs.Secp256k1Sign.WhoJourneyRISCV64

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

theorem Resources.pair (left : Resources r K i code)
    (right : Resources d K k code)
    (le re : CallSchedule K)
    (pub : Public i k) (common : Common r d) :
    ∃ X Y, Performed r K i code X ∧ Performed d K k code Y ∧
      X.observations r K i = Y.observations d K k ∧
      X.releases Y K i k code := by
  obtain ⟨routeEq,callEq⟩ := pub.toControlPublic.schedule
  cases skip : waiting i with
  | none =>
    obtain ⟨a,b,c,f,a₂,b₂,c₂,f₂,xs,first,second,bound,events,_,_⟩ :=
      left.opening.ignored_pair (code := scanLoan i.layout code) right.opening common pub.toSearchPublic skip
    refine ⟨.idle ⟨a,c,f,b,xs⟩,.idle ⟨a₂,c₂,f₂,b₂,xs⟩,⟨first,bound⟩,⟨second,bound⟩,?_,True.intro⟩
    simp only [Journey.observations,Journey.early,Journey.active,Option.map_some,Option.map_none]
    rw [routeEq,callEq,events]
  | some n =>
    let j : Fin 32 := ⟨n,waiting_bound skip⟩
    have also := pub.toSearchPublic.waiting_eq.symm.trans skip
    let scope := PacketEncode.packetScope (encoder i j.val) i.layout.frame (SendMessage.encoderLoan i.layout code)
    obtain ⟨A,B,X,Y,first,second,events,released⟩ :=
      (left.active j skip).complete (right.active j also) left.input right.input
        le.handshake re.handshake pub common (le.packet scope) (re.packet scope) le.tick re.tick
    refine ⟨.answer j A X,.answer j B Y,first,second,?_,⟨rfl,released⟩⟩
    simp only [Journey.observations,Journey.early,Journey.active,Option.map_some,Option.map_none]
    rw [routeEq,callEq,events]

theorem Resources.run (h : Resources r K i code) (env : CallSchedule K) :
    ∃ X, Performed r K i code X := by
  obtain ⟨X,_,run,_⟩ := h.pair h env env (Public.refl i) ⟨rfl,rfl,rfl⟩
  exact ⟨X,run⟩

end Discv5.OnWhoareyou.RISCV64
