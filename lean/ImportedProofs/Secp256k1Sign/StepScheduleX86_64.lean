import ImportedProofs.Secp256k1Sign.StepApproveX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word} {A : Crypto.Baseline.Authority}

variable {K L : Word → Prop} {v : Cpu}

structure PrepareGrant (P L K : Word → Prop) (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word)
    (s t : Cpu) (i : Input) (es : List Event) : Prop where
  source : StartingData P s i
  clock : ClockAccess l A base t
  seed : SeedGrant L l A base t (execute (clockTest ++ clockStores) t)
  queue : ∀ z, Seeded L l A base t (execute (clockTest ++ clockStores) t) z i es →
    QueueGrant L K l A base t z i

def PreparedRun (L K : Word → Prop) (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word)
    (t v : Cpu) (i : Input) (es : List Event) :=
  ∃ z, Seeded L l A base t (execute (clockTest ++ clockStores) t) z i es ∧
    LaidOut K l A base t z v i es

theorem Survey.prepare (h : Survey P l A base s t i)
    (b : Begin l A base s) (g : SurveyAccess P l A base s i)
    (ok : i.check = .ready es) (grant : PrepareGrant P L K l A base s t i es) :
    ∃ v, PreparedRun L K l A base t v i es := by
  have a := h.approve b g ok grant.source
  have c := grant.clock.run a.initial
  obtain ⟨z,r⟩ := c.reseed grant.seed a.clock ok
  obtain ⟨v,q⟩ := r.queue a.initial (grant.queue z r) ok a.capacity a.stream
  exact ⟨v,z,r,q⟩

end Discv5.Step.X86_64
