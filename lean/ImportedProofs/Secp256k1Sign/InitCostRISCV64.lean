import ImportedProofs.Secp256k1Sign.InitEntropyCostRISCV64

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

open Discv5.RecordBuild.RISCV64 (digestBudget)

def Charge (p : LeafPlan f) (label : SeedLabel) (a : Config) (events : ChildTrace) (n : Nat) :=
  match events with
  | .invalid tr => n = tr.cost
  | .built tr => ∃ entropy signing, EntropyCharge p label a tr.front.entropy entropy ∧
      SignCharge p a tr.sign signing ∧ n = tr.front.start.cost + tr.front.point.cost +
        entropy + tr.table.cost + signing + tr.tail.cost

def charged (l : LinkLayout) (a : Config) (children : Nat) :=
  localSteps l (cap4 a) (cap6 a) (route a) + children

noncomputable def instructionBudget (p : LeafPlan f) (a : Config) :=
  116 + (10482 + keyBudget + (226 + expandBudget) + (digestBudget p.link 64 + seedBudget) +
    58097 + buildBudget p a + 1231156)

theorem ChildRun.bound {calls} (h : ChildRun g label s a t calls) :
    ∃ n, Charge p label a calls n ∧ charged p.link a n ≤ instructionBudget p a := by
  cases h with
  | invalid run =>
    refine ⟨_,rfl,Nat.add_le_add (path_bound _ _ _ _) ?_⟩
    apply run.2.1.cost.trans
    exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans
      ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  | built txn =>
    have h := txn.run
    obtain ⟨signing,signed,lim⟩ := h.sign.cost h.front.scalar
    refine ⟨_,⟨_,signing,h.front.entropy.cost,signed,rfl⟩,Nat.add_le_add (path_bound _ _ _ _) ?_⟩
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add h.front.first.cost h.front.point.cost) (Nat.le_refl _))
        h.table.cost) lim) txn.tail.cost

end Discv5.Init.RISCV64
