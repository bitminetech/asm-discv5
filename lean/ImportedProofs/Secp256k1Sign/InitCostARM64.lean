import ImportedProofs.Secp256k1Sign.InitEntropyCostARM64

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordBuild.ARM64
open Discv5.RecordChange.ARM64 (linear)
open Crypto.HMACSHA256.ARM64 (decodedEvents frameEnterEvents frameReturnEvents)
open Crypto.Baseline (BorrowScope AccessEvent EnvironmentAccess DataRace)

set_option maxRecDepth 49000
set_option maxHeartbeats 3700000

variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {label : SeedLabel}
    {s t : State} {a : Config} {l : LinkLayout} {scope : BorrowScope}
    {back key rc : Address}

attribute [local irreducible] reference nodeId RecordBuild.reference RecordBuild.signature

def ChildTrace.cost : ChildTrace → Nat
  | .invalid tr => tr.cost
  | .built tr => tr.front.start.cost + tr.front.point.cost + tr.front.entropy.cost +
      tr.table.cost + tr.sign.steps + tr.tail.cost

def charged (l : LinkLayout) (a : Config) (calls : ChildTrace) :=
  localSteps l (route a) + calls.cost

noncomputable def instructionBudget (p : LeafPlan f) (s : State) (a : Config) :=
  90 + (1314 + KeyCall.budget + (28 + expandBudget) + (hashBudget + seedBudget) +
    26200 + buildBudget p s a + 153640)

theorem ChildRun.bound {calls} (h : ChildRun g label s a t calls) :
    charged p.link a calls ≤ instructionBudget p s a := by
  apply Nat.add_le_add (path_bound _ _)
  cases h with
  | invalid run =>
    apply run.2.1.cost.trans
    exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans
      ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  | built txn =>
    have h := txn.run
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add h.front.first.cost h.front.point.cost) h.front.entropy.cost)
        h.table.cost) (h.sign.cost s h.front.scalar)) txn.tail.cost

end Discv5.Init.ARM64
