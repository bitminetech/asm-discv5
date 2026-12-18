import Proofs.Discv5DeriveKeysRISCV64Walk

namespace Discv5.DeriveKeys.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (SamePermission WrapperFetchPermission dataTrace
  step_keeps_permissions step_preserves_permission fetchGranules)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxHeartbeats 2500000
set_option maxRecDepth 24000

variable {s t u v : CPU} {layout : LinkLayout} {base : Addr}

open private project from Proofs.Discv5DeriveKeysRISCV64Walk

variable {off : Nat} {block : List Site} {ops : List Instruction}

theorem LogicalLocalPath.preserve (path : LogicalLocalPath layout base s block t) :
    SamePermission s t ∧ (Installed layout base s.mem → Installed layout base t.mem) := by
  induction path with
  | nil => exact ⟨fun _ => rfl, id⟩
  | @cons s out site tail op atSite _ ih =>
    let i : Instruction := ⟨op, site.encoding.width⟩
    exact ⟨fun p => (step_keeps_permissions i s p).trans (ih.1 p),
      fun text => ih.2 (text.after i atSite.data)⟩

theorem Block.public (h : Block layout off block ops) (pc : s.pc = t.pc)
    (same : Discv5.Reseed.RISCV64.dataTrace ops s = Discv5.Reseed.RISCV64.dataTrace ops t) :
    wrapperObservations s block = wrapperObservations t block := by
  induction block generalizing s t off ops with
  | nil => rfl
  | cons site tail ih =>
    obtain ⟨included, projection, check⟩ := h
    cases ops with
    | nil => contradiction
    | cons i ops =>
      simp only [List.map_cons, List.cons.injEq] at projection
      simp only [accepts, Bool.and_eq_true] at check
      obtain ⟨⟨_, linear⟩, rest⟩ := check
      obtain ⟨found, width⟩ := project projection.1
      have count : (i.op.accesses s).length = (i.op.accesses t).length := by cases i.op <;> rfl
      rw [Discv5.Reseed.RISCV64.dataTrace, Discv5.Reseed.RISCV64.dataTrace] at same
      obtain ⟨access, remaining⟩ := List.append_inj same count
      simp only [wrapperObservations, found, width, pc, access]
      cases tail with
      | nil => rfl
      | cons next sites =>
        have ok : straight i.op = true := by simpa using linear
        have nextPC : (i.step s).pc = (i.step t).pc := by rw [linear_pc _ _ ok, linear_pc _ _ ok, pc]
        have later := ih ⟨fun x hit => included x (List.mem_cons_of_mem _ hit), projection.2, rest⟩
          nextPC remaining
        exact congrArg (List.append _) later

end Discv5.DeriveKeys.RISCV64
