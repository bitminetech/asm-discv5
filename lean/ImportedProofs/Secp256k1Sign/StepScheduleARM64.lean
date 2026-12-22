import ImportedProofs.Secp256k1Sign.StepApproveARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Zero.ARM64 (Within)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : State}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.HMACSHA256.ARM64 (decodedEvents)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

variable {K L : Word → Prop} {v : State}

structure PrepareGrant (P L K : Word → Prop) (l : LinkLayout) (base : Word)
    (s t : State) (i : Input) (es : List Event) : Prop where
  source : StartingData P s i
  clock : ClockAccess l base t
  seed : SeedGrant L l base t (runDecoded (clockTest ++ clockStores) t)
  queue : ∀ z, Seeded L l base t (runDecoded (clockTest ++ clockStores) t) z i es →
    QueueGrant L K l base t z i

def PreparedRun (L K : Word → Prop) (l : LinkLayout) (base : Word)
    (t v : State) (i : Input) (es : List Event) :=
  ∃ z, Seeded L l base t (runDecoded (clockTest ++ clockStores) t) z i es ∧
    LaidOut K l base t z v i es

theorem Survey.prepare (h : Survey P l base s t i)
    (g : SurveyAccess P l base s i)
    (ok : i.check = .ready es) (grant : PrepareGrant P L K l base s t i es) :
    ∃ v, PreparedRun L K l base t v i es := by
  have a := h.approve g ok grant.source
  have c := grant.clock.run a.initial
  obtain ⟨z,r⟩ := c.reseed grant.seed h.live a.clock ok
  obtain ⟨v,q⟩ := r.queue a.initial (grant.queue z r) ok a.capacity a.stream
  exact ⟨v,z,r,q⟩

end Discv5.Step.ARM64
