import ImportedProofs.Secp256k1Sign.LinearRISCV64

namespace Discv5.IDSign.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (WrapperFetchPermission)
open Discv5.LogDistance.RISCV64 (Site)

structure FetchForBlock (s : CPU) (sites : List Site) : Prop where
  aligned : ∀ i : Fin sites.length, ((sites.take i.val).foldl advanceSite s).pc.toNat % 2 = 0
  executable : ∀ i : Fin sites.length, WrapperFetchPermission ((sites.take i.val).foldl advanceSite s)
  encoding : ∀ i : Fin sites.length, let atStep := (sites.take i.val).foldl advanceSite s
    instructionBits atStep.mem atStep.pc = sites[i.val].encoding.fetchResult
  data : ∀ (i : Fin sites.length) (op : Op), scalarOp sites[i.val].instr = some op →
    let atStep := (sites.take i.val).foldl advanceSite s
    ∀ a ∈ op.accesses atStep, a.permitted atStep.mem = true

theorem entry_operands (linked : LinkLayout) :
    ∀ (i : Fin (entryPrefix linked).length),
    ((scalarOp (entryPrefix linked)[i.val].instr).map validOperands).getD false = true := by
  cases linked <;> decide +kernel

theorem argument_operands (edge : Edge) (linked : LinkLayout) :
    ∀ (i : Fin (edge.arguments linked).length),
    ((scalarOp (edge.arguments linked)[i.val].instr).map validOperands).getD false = true := by
  cases edge <;> cases linked <;> decide +kernel

private theorem projected_of_valid (site : Site)
    (valid : ((scalarOp site.instr).map validOperands).getD false = true) :
    ∃ op, scalarOp site.instr = some op ∧ validOperands op = true := by
  cases found : scalarOp site.instr with
  | none => simp [found] at valid
  | some op => exact ⟨op, rfl, by simpa only [found, Option.map_some, Option.getD_some] using valid⟩

theorem entry_path (linked : LinkLayout) (base : Addr) (s : CPU) (start : s.pc = base)
    (grants : FetchForBlock s (entryPrefix linked)) :
    LogicalLocalPath linked base s (entryPrefix linked) (entryState s) := by
  have chain := local_path_of_indexed (linked := linked) (base := base) (s := s)
    (block := entryPrefix linked) (fun i => by
      obtain ⟨op, projected, valid⟩ := projected_of_valid (entryPrefix linked)[i.val] (entry_operands linked i)
      have included : (entryPrefix linked)[i.val] ∈ sites linked := by
        apply List.mem_of_mem_take
        exact List.getElem_mem _
      exact ⟨op, included, entry_pc_before linked base s start i, projected,
        grants.aligned i, grants.executable i, grants.encoding i, valid, grants.data i op projected⟩)
  have effect := fold_projected_ops (s := s) (entry_ops linked)
  unfold entryPrefix at chain
  rw [effect] at chain
  exact chain

theorem argument_path (edge : Edge) (linked : LinkLayout) (base : Addr) (s : CPU)
    (start : s.pc = base + BitVec.ofNat 64 edge.setupOffset)
    (grants : FetchForBlock s (edge.arguments linked)) :
    LogicalLocalPath linked base s (edge.arguments linked) (edge.prepare s) := by
  have chain := local_path_of_indexed (linked := linked) (base := base) (s := s)
    (block := edge.arguments linked) (fun i => by
      obtain ⟨op, projected, valid⟩ := projected_of_valid ((edge.arguments linked)[i.val]) (argument_operands edge linked i)
      have included : (edge.arguments linked)[i.val] ∈ sites linked := by
        have member : (edge.arguments linked)[i.val] ∈ edge.arguments linked := List.getElem_mem _
        cases edge <;> exact List.mem_of_mem_drop (List.mem_of_mem_take member)
      exact ⟨op, included, argument_pc_before edge linked base s start i, projected,
        grants.aligned i, grants.executable i, grants.encoding i, valid, grants.data i op projected⟩)
  have effect := fold_projected_ops (s := s) (edge.argument_ops linked)
  rw [effect] at chain
  exact chain

end Discv5.IDSign.RISCV64
