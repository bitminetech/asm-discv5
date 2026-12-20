import ImportedProofs.Secp256k1Sign.BlockRISCV64
import ImportedProofs.Secp256k1Sign.ArgumentsRISCV64

namespace Discv5.IDSign.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site)

def linear : Op → Bool
  | .branch .. | .jump .. | .ret => false
  | _ => true

def isLinear (site : Site) : Bool :=
  ((scalarOp site.instr).map linear).getD false

private theorem linear_step_pc (s : CPU) (op : Op) (n : Nat) (ok : linear op = true) :
    ((⟨op, n⟩ : Instruction).step s).pc = s.pc + BitVec.ofNat 64 n := by
  cases op <;> first | rfl | contradiction

attribute [local irreducible] scalarOp in
theorem advance_site_pc {s : CPU} {site : Site} (ok : isLinear site = true) :
    (advanceSite s site).pc = s.pc + BitVec.ofNat 64 site.encoding.width := by
  unfold isLinear at ok
  unfold advanceSite
  generalize scalarOp site.instr = projected at *
  cases projected with
  | none => contradiction
  | some op => exact linear_step_pc s op site.encoding.width ok

def blockLength (block : List Site) : Nat := (block.map (·.encoding.width)).sum

theorem linear_block_pc {s : CPU} {block : List Site} (ok : block.all isLinear = true) :
    (block.foldl advanceSite s).pc = s.pc + BitVec.ofNat 64 (blockLength block) := by
  induction block generalizing s with
  | nil => simp [blockLength]
  | cons site rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    rw [List.foldl_cons, ih ok.2, advance_site_pc ok.1]
    simp [blockLength, BitVec.ofNat_add, BitVec.add_assoc]

theorem entry_linear (layout : LinkLayout) : (entryPrefix layout).all isLinear = true := by
  cases layout <;> decide +kernel

theorem arguments_linear (edge : Edge) (layout : LinkLayout) :
    (edge.arguments layout).all isLinear = true := by
  cases edge <;> cases layout <;> decide +kernel

theorem entry_offsets (layout : LinkLayout) (i : Fin (entryPrefix layout).length) :
    (entryPrefix layout)[i.val].offset = blockLength ((entryPrefix layout).take i.val) := by
  cases layout <;> exact (by decide +kernel :
    ∀ j : Fin (entryPrefix _).length,
      (entryPrefix _)[j.val].offset = blockLength ((entryPrefix _).take j.val)) i

def Edge.setupOffset : Edge → Nat
  | .domain => 0x22
  | .challenge => 0x32
  | .ephemeral => 0x3c
  | .destination => 0x46
  | .digest => 0x50
  | .sign => 0x5e

theorem argument_offsets (edge : Edge) (layout : LinkLayout) (i : Fin (edge.arguments layout).length) :
    (edge.arguments layout)[i.val].offset =
      edge.setupOffset + blockLength ((edge.arguments layout).take i.val) := by
  cases edge <;> cases layout <;> exact (by decide +kernel :
    ∀ j : Fin (Edge.arguments _ _).length,
      (Edge.arguments _ _)[j.val].offset =
        Edge.setupOffset _ + blockLength ((Edge.arguments _ _).take j.val)) i

theorem entry_pc_before (linked : LinkLayout) (base : Addr) (s : CPU) (pc : s.pc = base)
    (i : Fin (entryPrefix linked).length) :
    (((entryPrefix linked).take i.val).foldl advanceSite s).pc =
      base + BitVec.ofNat 64 (entryPrefix linked)[i.val].offset := by
  have linearPrefix : ((entryPrefix linked).take i.val).all isLinear = true := by
    rw [List.all_eq_true]
    intro site member
    exact (List.all_eq_true.mp (entry_linear linked)) site (List.mem_of_mem_take member)
  rw [linear_block_pc linearPrefix, pc, entry_offsets]

theorem argument_pc_before (edge : Edge) (linked : LinkLayout) (base : Addr) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 edge.setupOffset) (i : Fin (edge.arguments linked).length) :
    (((edge.arguments linked).take i.val).foldl advanceSite s).pc =
      base + BitVec.ofNat 64 (edge.arguments linked)[i.val].offset := by
  have linearPrefix : ((edge.arguments linked).take i.val).all isLinear = true := by
    rw [List.all_eq_true]
    intro site member
    exact (List.all_eq_true.mp (arguments_linear edge linked)) site (List.mem_of_mem_take member)
  rw [linear_block_pc linearPrefix, pc, argument_offsets, BitVec.ofNat_add, BitVec.add_assoc]

end Discv5.IDSign.RISCV64
