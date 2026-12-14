import ImportedProofs.Discv5ChallengeNew.RISCV64.FindState

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline (Address)
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.RISCV64.LinuxRAM
open Discv5.NodeFind.RISCV64
open Discv5.Reseed.RISCV64 (Populated put_populated)
open Discv5.SetEndpoint.RISCV64 (decodeGPR assignGPR regNumber numberedReg
  assignGPR_run read_gpr_known load_byte_result load_word_result store_word_result)

set_option maxRecDepth 14000
set_option maxHeartbeats 3800000


inductive FindScalar : instruction → Prop where
  | immediate (imm : BitVec 12) (src dst : regidx) (op : iop) :
      FindScalar (.ITYPE (imm, src, dst, op))
  | binary (a b dst : regidx) (op : rop) : FindScalar (.RTYPE (b, a, dst, op))
  | upper (imm : BitVec 20) (dst : regidx) : FindScalar (.UTYPE (imm, dst, .LUI))
  | jump (imm : BitVec 21) (dst : regidx) : FindScalar (.JAL (imm, dst))
  | branch (imm : BitVec 13) (a b : regidx) (op : bop) : FindScalar (.BTYPE (imm, b, a, op))
  | resume (imm : BitVec 12) (src dst : regidx) : FindScalar (.JALR (imm, src, dst))
  | load (imm : BitVec 12) (src dst : regidx) : FindScalar (.LOAD (imm, src, dst, false, 8))
  | store (imm : BitVec 12) (value address : regidx) : FindScalar (.STORE (imm, value, address, 8))
  | byte (imm : BitVec 12) (src dst : regidx) : FindScalar (.LOAD (imm, src, dst, true, 1))

structure FindShape (offset : Nat) (op : instruction) : Prop where
  supported : FindScalar op
  writable : findDestination op = true
  aligned : offset % 2 = 0
  even : match op with
    | .BTYPE (imm, _, _, _) => (imm.signExtend 64).toNat % 2 = 0
    | .JAL (imm, _) => (imm.signExtend 64).toNat % 2 = 0
    | _ => True

theorem find_site_shape {site : Site} (inside : site ∈ Discv5.NodeFind.RISCV64.sites) :
    FindShape site.offset site.scalar := by
  simp only [Discv5.NodeFind.RISCV64.sites, List.mem_cons, List.not_mem_nil, or_false] at inside
  repeat' rcases inside with rfl | inside
  all_goals refine ⟨?_, rfl, by decide, ?_⟩
  all_goals first | exact .immediate _ _ _ _ | exact .binary _ _ _ _ | exact .upper _ _ |
    exact .jump _ _ | exact .branch _ _ _ _ | exact .resume _ _ _ |
    exact .load _ _ _ | exact .store _ _ _ | exact .byte _ _ _ | trivial

theorem compare_site_shape {site : Discv5.LoadBE.RISCV64.Site} (inside : site ∈ Discv5.Model.ByteEqual.RISCV64.sites) :
    FindShape site.offset site.scalar := by
  simp only [Discv5.Model.ByteEqual.RISCV64.sites, List.mem_cons, List.not_mem_nil, or_false] at inside
  repeat' rcases inside with rfl | inside
  all_goals refine ⟨?_, rfl, by decide, ?_⟩
  all_goals first | exact .immediate _ _ _ _ | exact .binary _ _ _ _ | exact .upper _ _ |
    exact .jump _ _ | exact .branch _ _ _ _ | exact .resume _ _ _ |
    exact .load _ _ _ | exact .store _ _ _ | exact .byte _ _ _ | trivial

structure FindMemory (p : Placement) (initial current : Machine) (op : instruction) : Prop where
  word : ∀ imm src dst, op = .LOAD (imm, src, dst, false, 8) →
    ∃ origin, decodeGPR current src = some origin ∧
      (origin + imm.signExtend 64).toNat % 8 = 0 ∧
      (origin + imm.signExtend 64 = context initial ∨ Span (stack initial) (origin + imm.signExtend 64) 8)
  byte : ∀ imm src dst, op = .LOAD (imm, src, dst, true, 1) →
    ∃ origin, decodeGPR current src = some origin ∧ DataBytes p initial (origin + imm.signExtend 64)
  store : ∀ imm src dst, op = .STORE (imm, src, dst, 8) →
    ∃ origin value, decodeGPR current src = some value ∧ decodeGPR current dst = some origin ∧
      Span (stack initial) (origin + imm.signExtend 64) 8 ∧ (origin + imm.signExtend 64).toNat % 8 = 0

structure FindGrantAt (p : Placement) (initial current : Machine) (pc : Address) (op : instruction)
    : Prop extends FindMemory p initial current op where
  jump : ∀ imm dst, op = .JAL (imm, dst) → Sail.BitVec.access (pc + imm.signExtend 64) 0 = 0#1
  branch : ∀ imm a b kind, op = .BTYPE (imm, b, a, kind) →
    Sail.BitVec.access (pc + imm.signExtend 64) 0 = 0#1

private theorem even_target {base delta : Address} (b : base.toNat % 4 = 0)
    (offset : Nat) (o : offset % 2 = 0) (d : delta.toNat % 2 = 0) :
    Sail.BitVec.access (base + BitVec.ofNat 64 offset + delta) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  have baseEven : base.toNat % 2 = 0 := by omega
  have wrap (x : Nat) : x % 2 ^ 64 % 2 = x % 2 :=
    Nat.mod_mod_of_dvd x (by decide)
  have inner : (base.toNat + offset % 2 ^ 64) % 2 = 0 := by
    rw [Nat.add_mod, wrap, baseEven, o]
  rw [wrap, Nat.add_mod, wrap, inner, d]

theorem FindMemory.grant {p : Placement} {initial s : Machine} {base : Address}
    {offset : Nat} {op : instruction} (mem : FindMemory p initial s op)
    (shape : FindShape offset op) (alignment : base.toNat % 4 = 0) :
    FindGrantAt p initial s (base + BitVec.ofNat 64 offset) op := by
  refine ⟨mem, ?_, ?_⟩
  · intro imm dst eq
    subst op
    exact even_target alignment _ shape.aligned shape.even
  · intro imm a b kind eq
    subst op
    exact even_target alignment _ shape.aligned shape.even

end Discv5.ChallengeNew.RISCV64
