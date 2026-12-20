import ImportedProofs.Secp256k1Sign.RecordLoaderRISCV64
import ImportedProofs.Secp256k1Sign.LinearRISCV64

namespace Discv5.RecordBuild.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site)
open Discv5.IDSign.RISCV64 (linear)
open Discv5.Reseed.RISCV64 (step_preserves_permission)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

def straight : Nat → List Site → List Instruction → Bool
  | _, [], [] => true
  | off, site :: rest, i :: tail =>
    off == site.offset && linear i.op && straight (off + i.bytes) rest tail
  | _, _, _ => false

theorem linear_execution (s : CPU) (i : Instruction) (ok : linear i.op = true) :
    (i.step s).pc = s.pc + BitVec.ofNat 64 i.bytes := by
  rcases i with ⟨op, width⟩
  cases op <;> first | rfl | contradiction

theorem straight_path {linked : LinkLayout} {s : CPU} {off : Nat}
    {block : List Site} {ops : List Instruction}
    (loaded : CallerCode linked s) (start : s.pc = linkedAddress linked + BitVec.ofNat 64 off)
    (included : ∀ site ∈ block, site ∈ sites linked)
    (projected : block.map (fun site => aesInstruction (site.encoding.width, site.instr)) =
      ops.map (some ∘ ordinary))
    (aligned : straight off block ops = true)
    (allowed : ∀ a ∈ Reseed.RISCV64.dataTrace ops s, a.permitted s.mem = true) :
    LogicalLocalPath linked (linkedAddress linked) s block
      (ops.foldl (fun q i => i.step q) s) := by
  induction block generalizing s off ops with
  | nil =>
    cases ops with
    | nil => exact .nil _
    | cons => contradiction
  | cons site rest ih =>
    cases ops with
    | nil => contradiction
    | cons i tail =>
      simp only [List.map_cons, List.cons.injEq, Function.comp_apply] at projected
      simp only [straight, Bool.and_eq_true, beq_iff_eq] at aligned
      have step := loaded.scalar (included site (by simp)) (aligned.1.1 ▸ start) projected.1
        (fun a mem => allowed a (List.mem_append_left _ mem))
      have pc : (i.step s).pc = linkedAddress linked + BitVec.ofNat 64 (off + i.bytes) := by
        rw [linear_execution s i aligned.1.2, start, BitVec.add_assoc, BitVec.ofNat_add]
      have code : CallerCode linked (i.step s) := loaded.after step
      have next := ih code pc (fun x h => included x (List.mem_cons_of_mem _ h)) projected.2 aligned.2
        (fun a mem => step_preserves_permission i s a (allowed a (List.mem_append_right _ mem)))
      exact .cons step next

def opening : List Instruction := ⟨.addi 5 0 (-4096),2⟩ :: prefixOps

theorem entry_straight (layout : LinkLayout) : straight 0 (entryPrefix layout) opening = true := by
  cases layout <;> decide +kernel

theorem entry_data (s : CPU) :
    Reseed.RISCV64.dataTrace opening s =
      ([0,1,2,3,4,5,6,7,8,11,12].map (fun i =>
        Access.write (frameSP s + BitVec.ofNat 64 (i * 8)) .double)) ++
        [.read (s.reg 10 + 104) .double] := by
  simp (config := {decide := true}) [Reseed.RISCV64.dataTrace, opening, prefixOps, savedRegs, Instruction.step,
    Op.accesses, CPU.advance, CPU.put, CPU.reg, CPU.write, frameSP, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem entry_loaded {linked : LinkLayout} {s : CPU}
    (loader : CallerCode linked s) (pc : s.pc = linkedAddress linked)
    (stack : ∀ i < 13, (Access.write (frameSP s + BitVec.ofNat 64 (i * 8)) .double).permitted s.mem = true)
    (seqRead : (Access.read (s.reg 10 + 104) .double).permitted s.mem = true) :
    LogicalLocalPath linked (linkedAddress linked) s (entryPrefix linked) (openedState s) := by
  have allowed : ∀ a ∈ Reseed.RISCV64.dataTrace opening s, a.permitted s.mem = true := by
    intro a mem
    rw [entry_data] at mem
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at mem
    rcases mem with ⟨j, fit, rfl⟩ | rfl
    · have range : ∀ j ∈ [0,1,2,3,4,5,6,7,8,11,12], j < 13 := by decide +kernel
      exact stack j (range j fit)
    · exact seqRead
  have start : s.pc = linkedAddress linked + BitVec.ofNat 64 0 := by simp [pc]
  have effect : opening.foldl (fun q i => i.step q) s = openedState s := by
    have first : (⟨.addi 5 0 (-4096),2⟩ : Instruction).step s = afterLui s := by
      simp [afterLui,Instruction.step,CPU.reg]
    rw [opening, List.foldl_cons, first]
    rfl
  rw [← effect]
  exact straight_path (block := entryPrefix linked) (ops := opening) loader start
    (fun _ h => List.mem_of_mem_take h) (entry_projection linked) (entry_straight linked) allowed

end Discv5.RecordBuild.RISCV64
