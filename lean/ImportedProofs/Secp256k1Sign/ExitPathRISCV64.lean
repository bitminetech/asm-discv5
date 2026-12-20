import ImportedProofs.Secp256k1Sign.StagesRISCV64
import ImportedProofs.Secp256k1Sign.ReturnRISCV64

namespace Discv5.IDSign.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def exitSuffix (layout : LinkLayout) := (sites layout).drop 43

theorem exit_positions (linked : LinkLayout) :
    ∀ i : Fin (exitSuffix linked).length,
      ((exitSuffix linked).take i.val).all isLinear = true ∧
      (exitSuffix linked)[i.val].offset = 0x70 + blockLength ((exitSuffix linked).take i.val) ∧
      ((scalarOp (exitSuffix linked)[i.val].instr).map validOperands).getD false = true := by
  cases linked <;> decide +kernel

theorem exit_pc_before (linked : LinkLayout) (base : Addr) (s : CPU)
    (start : s.pc = base + 0x70#64) (i : Fin (exitSuffix linked).length) :
    (((exitSuffix linked).take i.val).foldl advanceSite s).pc =
      base + BitVec.ofNat 64 (exitSuffix linked)[i.val].offset := by
  obtain ⟨linearPrefix, offset, _⟩ := exit_positions linked i
  rw [linear_block_pc linearPrefix, offset, start, BitVec.ofNat_add, BitVec.add_assoc]

theorem exit_path (linked : LinkLayout) (base : Addr) (s : CPU)
    (start : s.pc = base + 0x70#64) (grants : FetchForBlock s (exitSuffix linked)) :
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
  unfold exitSuffix at chain
  rw [fold_projected_ops (s := s) (exit_ops linked)] at chain
  exact chain

def statusSites (linked : LinkLayout) (badKey : Bool) :=
  ((sites linked).drop 40).take (if badKey then 3 else 2)

def statusOps (badKey : Bool) : List Instruction :=
  if badKey then [loadFour, skipInvalid, invalid] else [loadFour, skipInvalid]

theorem status_layout (linked : LinkLayout) (badKey : Bool) :
    (statusSites linked badKey).map project = (statusOps badKey).map some ∧
    ∀ i : Fin (statusSites linked badKey).length,
      (statusSites linked badKey)[i.val].offset = 0x68 + (if i.val = 2 then 6 else i.val * 2) ∧
      ((scalarOp (statusSites linked badKey)[i.val].instr).map validOperands).getD false = true := by
  cases linked <;> cases badKey <;> decide +kernel

private theorem status_fold (linked : LinkLayout) (s : CPU) :
    ((statusSites linked (decide (s.reg 10#5 = 4#64))).foldl advanceSite s) = translate s := by
  rw [fold_projected_ops (s := s) (status_layout linked _).1]
  by_cases ok : s.reg 10#5 = 4#64
  · simp [statusOps, translate, ok]
  · simp [statusOps, translate, ok]

theorem status_pc_before (linked : LinkLayout) (base : Addr) (s : CPU)
    (start : s.pc = base + 0x68#64)
    (i : Fin (statusSites linked (decide (s.reg 10#5 = 4#64))).length) :
    let block := statusSites linked (decide (s.reg 10#5 = 4#64))
    ((block.take i.val).foldl advanceSite s).pc = base + BitVec.ofNat 64 block[i.val].offset := by
  let badKey := decide (s.reg 10#5 = 4#64)
  let block := statusSites linked badKey
  have layout := status_layout linked badKey
  have offset := (layout.2 i).1
  have len : block.length = if badKey then 3 else 2 := by
    have sizes := congrArg List.length layout.1
    simp only [List.length_map] at sizes
    have count (takeBranch : Bool) : (statusOps takeBranch).length = if takeBranch then 3 else 2 := by
      cases takeBranch <;> rfl
    exact sizes.trans (count badKey)
  have limit : i.val < 3 := by
    apply Nat.lt_of_lt_of_le i.isLt
    rw [len]
    split <;> decide
  change ((block.take i.val).foldl advanceSite s).pc = _
  rw [show block[i.val].offset = _ from offset]
  have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases cases with zero | one | two
  · simpa [zero] using start
  · have first : (block.take i.val).map project = [loadFour].map some := by
      rw [one, List.map_take, show block.map project = _ from layout.1]
      cases badKey <;> rfl
    rw [fold_projected_ops (s := s) first, one]
    simp [loadFour, Instruction.step, CPU.advance, CPU.put, start, BitVec.add_assoc]
  · have first : (block.take i.val).map project = [loadFour, skipInvalid].map some := by
      rw [two, List.map_take, show block.map project = _ from layout.1]
      cases badKey <;> rfl
    have rejected : s.reg 10#5 = 4#64 := by
      by_contra ok
      have short : block.length = 2 := by simp [len, badKey, ok]
      have inside := i.isLt
      change i.val < block.length at inside
      omega
    simp (config := {decide := true}) [CPU.reg] at rejected
    rw [fold_projected_ops (s := s) first, two]
    simp (config := {decide := true}) [loadFour,skipInvalid,Instruction.step,CPU.reg,
      CPU.advance,CPU.put,Branch.taken,rejected,start,BitVec.add_assoc]

theorem status_path (linked : LinkLayout) (base : Addr) (s : CPU)
    (start : s.pc = base + 0x68#64)
    (grants : FetchForBlock s (statusSites linked (decide (s.reg 10#5 = 4#64)))) :
    LogicalLocalPath linked base s (statusSites linked (decide (s.reg 10#5 = 4#64))) (translate s) := by
  let badKey := decide (s.reg 10#5 = 4#64)
  let block := statusSites linked badKey
  have layout := status_layout linked badKey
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
  rw [show block.foldl advanceSite s = translate s from status_fold linked s] at chain
  exact chain

end Discv5.IDSign.RISCV64
