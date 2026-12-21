import ImportedProofs.Secp256k1Sign.InitBeginRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (PeerPlatform VirtualState PeerWrite PeerLocalPath)
open Discv5.RecordChange.RISCV64 (Projected projection)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 57000
set_option maxHeartbeats 4900000
attribute [local irreducible] reference nodeId RecordBuild.reference RecordBuild.signature

variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {label : SeedLabel}
    {s t u v : CPU} {a b : Config} {m n : RegisterMachine} {d : Fn} {e : Edge}
variable {q : Boot g label a} {xs : History} {ys : Callees}

def history (j : Journey) (a : Config) : History :=
  (path (route a)).map fun b => (b,j b)

theorem Begun.denied {tr} (h : Begun q u v tr) (env : Hardware q)
    (bad : a.scalar = none) :
    let j := openingAt q.cpu u v
    Recorded g label q.cpu a j (.invalid tr) ∧
      Reached q (history j a) (keyCallees tr) (returned (j .exit)) := by
  have front := q.access.stage.front
  have invalid : Refused p q.cpu a u v tr :=
    ⟨bad,h.started,h.started.invalid front.isolation bad front.exit⟩
  have h' : Recorded g label q.cpu a (openingAt q.cpu u v) (.invalid tr) := .invalid invalid
  have mem : Block.exit ∈ path (route a) := by rw [route_rejected bad];decide +kernel
  have skip := h.reached.step env.toPlatform .rejectKey trivial rfl
  have done := skip.step env.toPlatform .exit (h'.located q.access mem) rfl
  refine ⟨h',?_⟩
  rw [history,route_rejected bad]
  exact done

end Discv5.Init.RISCV64
