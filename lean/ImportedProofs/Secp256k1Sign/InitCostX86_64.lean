import ImportedProofs.Secp256k1Sign.InitEntropyCostX86_64

namespace Discv5.Init.X86_64

open X86
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.X86_64 (Covered covered_add covered_self parent_append popTrace popped_view)
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.Poly1305.X86_64 (enteredCaller entered_caller_state caller_enter_execution)
set_option maxRecDepth 46000
set_option maxHeartbeats 6800000

open Crypto.HMACSHA256.X86_64 (saveSlots returnSlots popInstruction release_step pop_step)
open Crypto.Kzg.FrMul.X86_64 (pushInstruction call_push_step)
open Crypto.Poly1305.X86_64 (callerEnter move)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape)
open Discv5.IDSign.X86_64 (parent_events)


open Crypto.HMACSHA256.X86_64 (saveRegister restoreSlot releaseFrame)

open Crypto.Baseline (BorrowScope AccessEvent)
variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {label : SeedLabel}
    {s t : Cpu} {a : Config} {l : LinkLayout} {scope : BorrowScope}

attribute [local irreducible] reference nodeId RecordBuild.reference RecordBuild.signature

def ChildTrace.cost : ChildTrace → Nat
  | .invalid tr => tr.cost
  | .built tr => tr.front.start.cost + tr.front.point.cost + tr.front.entropy.cost +
      tr.table.cost + tr.sign.steps + tr.tail.cost

def charged (l : LinkLayout) (a : Config) (calls : ChildTrace) :=
  localSteps l (route a) + calls.cost

noncomputable def instructionBudget (p : LeafPlan f) (s : Cpu) (a : Config) :=
  93 + (2101 + KeyCall.budget + (36 + expandBudget) + (hashBudget + seedBudget) +
    26200 + buildBudget p s a + 245401)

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

end Discv5.Init.X86_64
