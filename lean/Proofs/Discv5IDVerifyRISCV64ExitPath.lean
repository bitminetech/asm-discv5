import Proofs.Discv5IDVerifyRISCV64Stages
import Proofs.Discv5IDVerifyRISCV64Exit

namespace Discv5.IDVerify.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort

theorem exit_positions (linked : LinkLayout) :
    ∀ i : Fin (exitSuffix linked).length,
      ((exitSuffix linked).take i.val).all isLinear = true ∧
      (exitSuffix linked)[i.val].offset = 0x78 + blockLength ((exitSuffix linked).take i.val) ∧
      ((scalarOp (exitSuffix linked)[i.val].instr).map validOperands).getD false = true := by
  cases linked <;> decide +kernel

theorem exit_pc_before (linked : LinkLayout) (base : Addr) (s : CPU)
    (start : s.pc = base + 0x78#64) (i : Fin (exitSuffix linked).length) :
    (((exitSuffix linked).take i.val).foldl advanceSite s).pc =
      base + BitVec.ofNat 64 (exitSuffix linked)[i.val].offset := by
  obtain ⟨linearPrefix, offset, _⟩ := exit_positions linked i
  rw [linear_block_pc linearPrefix, offset, start, BitVec.ofNat_add, BitVec.add_assoc]

theorem exit_path (linked : LinkLayout) (base : Addr) (s : CPU)
    (start : s.pc = base + 0x78#64) (grants : FetchForBlock s (exitSuffix linked)) :
    LogicalLocalPath linked base s (exitSuffix linked) (exitState s) := by
  have chain := local_path_of_indexed (linked := linked) (base := base) (s := s)
    (block := exitSuffix linked) (fun i => by
      have admission := (exit_positions linked i).2.2
      cases decoded : scalarOp (exitSuffix linked)[i.val].instr with
      | none => simp [decoded] at admission
      | some op =>
        have valid : validOperands op = true := by simpa only [decoded, Option.map_some, Option.getD_some] using admission
        have included : (exitSuffix linked)[i.val] ∈ sites linked :=
          List.mem_of_mem_drop (List.getElem_mem _)
        have pc := exit_pc_before linked base s start i
        exact ⟨op, included, pc, decoded, grants.aligned i, grants.executable i,
          grants.encoding i, valid, grants.data i op decoded⟩)
  rw [fold_projected_ops (s := s) (exit_ops linked)] at chain
  exact chain

def statusSites (linked : LinkLayout) (accepted : Bool) :=
  ((sites linked).drop 44).take (if accepted then 1 else 2)

def statusOps (accepted : Bool) : List Instruction :=
  if accepted then [checkStatus] else [checkStatus, invalidStatus]

theorem status_layout (linked : LinkLayout) (accepted : Bool) :
    (statusSites linked accepted).map projectSite = (statusOps accepted).map some ∧
    ∀ i : Fin (statusSites linked accepted).length,
      (statusSites linked accepted)[i.val].offset = 0x74 + i.val * 2 ∧
      ((scalarOp (statusSites linked accepted)[i.val].instr).map validOperands).getD false = true := by
  cases linked <;> cases accepted <;> decide +kernel

private theorem status_fold (linked : LinkLayout) (s : CPU) :
    ((statusSites linked (decide (s.reg 10#5 = 0#64))).foldl advanceSite s) = statusExit s := by
  rw [fold_projected_ops (s := s) (status_layout linked _).1]
  by_cases ok : s.reg 10#5 = 0#64
  · simp [statusOps, statusExit, ok]
  · simp [statusOps, statusExit, ok]

theorem status_pc_before (linked : LinkLayout) (base : Addr) (s : CPU)
    (start : s.pc = base + 0x74#64)
    (i : Fin (statusSites linked (decide (s.reg 10#5 = 0#64))).length) :
    let block := statusSites linked (decide (s.reg 10#5 = 0#64))
    ((block.take i.val).foldl advanceSite s).pc = base + BitVec.ofNat 64 block[i.val].offset := by
  let accepted := decide (s.reg 10#5 = 0#64)
  let block := statusSites linked accepted
  have layout := status_layout linked accepted
  have offset := (layout.2 i).1
  have len : block.length = if accepted then 1 else 2 := by
    have sizes := congrArg List.length layout.1
    simp only [List.length_map] at sizes
    have count (takeBranch : Bool) : (statusOps takeBranch).length = if takeBranch then 1 else 2 := by
      cases takeBranch <;> rfl
    exact sizes.trans (count accepted)
  have limit : i.val < 2 := by
    apply Nat.lt_of_lt_of_le i.isLt
    rw [len]
    split <;> decide
  have cases : i.val = 0 ∨ i.val = 1 := by omega
  change ((block.take i.val).foldl advanceSite s).pc = _
  rw [show block[i.val].offset = 0x74 + i.val * 2 from offset]
  rcases cases with zero | one
  · simpa [zero] using start
  · have first : (block.take i.val).map projectSite = [checkStatus].map some := by
      rw [one, List.map_take, show block.map projectSite = _ from layout.1]
      cases accepted <;> rfl
    have rejected : s.reg 10#5 ≠ 0#64 := by
      intro ok
      have full : accepted = true := decide_eq_true ok
      have short : block.length ≤ 1 := by rw [len, full]; decide
      have fit := Nat.lt_of_lt_of_le i.isLt short
      omega
    rw [fold_projected_ops (s := s) first, one]
    simp [branch_effect, rejected, CPU.advance, start, BitVec.add_assoc]

theorem status_path (linked : LinkLayout) (base : Addr) (s : CPU)
    (start : s.pc = base + 0x74#64)
    (grants : FetchForBlock s (statusSites linked (decide (s.reg 10#5 = 0#64)))) :
    LogicalLocalPath linked base s (statusSites linked (decide (s.reg 10#5 = 0#64))) (statusExit s) := by
  let accepted := decide (s.reg 10#5 = 0#64)
  let block := statusSites linked accepted
  have layout := status_layout linked accepted
  have chain := local_path_of_indexed (linked := linked) (base := base) (s := s)
    (block := block) (fun i => by
      have admission := (layout.2 i).2
      have projected : ∃ op, scalarOp block[i.val].instr = some op ∧ validOperands op = true := by
        have validList := admission
        cases raw : scalarOp block[i.val].instr with
        | none => simp only [block] at raw; simp [raw] at validList
        | some operation =>
          refine ⟨operation, rfl, ?_⟩
          simp only [block] at raw
          simpa only [raw, Option.map_some, Option.getD_some] using validList
      obtain ⟨op, decoded, valid⟩ := projected
      have included : block[i.val] ∈ sites linked :=
        List.mem_of_mem_drop (List.mem_of_mem_take (List.getElem_mem _))
      have pc := status_pc_before linked base s start i
      exact ⟨op, included, pc, decoded, grants.aligned i, grants.executable i,
        grants.encoding i, valid, grants.data i op decoded⟩)
  rw [show block.foldl advanceSite s = statusExit s from status_fold linked s] at chain
  exact chain

end Discv5.IDVerify.RISCV64
