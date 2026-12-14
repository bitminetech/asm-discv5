import ImportedProofs.Discv5SendWhoareyouRISCV64.SendPeerGrants
import Proofs.Discv5SendPacketRISCV64Grants

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D
open Discv5.Baseline (Address)
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement observe)
open Discv5.RISCV64.LinuxRAM
open Discv5.SendPacket.RISCV64
open Discv5.SetEndpoint.RISCV64 (decodeGPR)

set_option maxRecDepth 10000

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

private theorem jump_displacement {site : Site} {imm : BitVec 21} {dst : regidx}
    (inside : site ∈ sites) (opcode : site.scalar = .JAL (imm, dst)) :
    (imm.signExtend 64).toNat % 2 = 0 := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at inside
  repeat' rcases inside with rfl | inside
  all_goals
    first
    | cases opcode
      decide +kernel
    | contradiction

private theorem branch_displacement {site : Site} {imm : BitVec 13} {a b : regidx} {kind : bop}
    (inside : site ∈ sites) (opcode : site.scalar = .BTYPE (imm, b, a, kind)) :
    (imm.signExtend 64).toNat % 2 = 0 := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at inside
  repeat' rcases inside with rfl | inside
  all_goals
    first
    | cases opcode
      decide +kernel
    | contradiction

structure QueueWordRegisters (s : Machine) (site : Site) : Prop where
  load : ∀ imm src dst, site.scalar = .LOAD (imm, src, dst, false, 8) →
    ∃ origin, decodeGPR s src = some origin ∧
      effectiveAddress s site = origin + imm.signExtend 64 ∧
      (origin + imm.signExtend 64).toNat % 8 = 0
  store : ∀ imm src dst, site.scalar = .STORE (imm, src, dst, 8) →
    ∃ origin value, decodeGPR s src = some value ∧ decodeGPR s dst = some origin ∧
      effectiveAddress s site = origin + imm.signExtend 64 ∧
      (origin + imm.signExtend 64).toNat % 8 = 0

private theorem address_aligned {origin : Address} {imm : BitVec 12}
    (start : origin.toNat % 8 = 0) (offset : (imm.signExtend 64).toNat % 8 = 0) :
    (origin + imm.signExtend 64).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),
    Nat.add_mod, start, offset]

theorem queue_word_registers {s : Machine} {site : Site} (inside : site ∈ sites)
    (present : ∀ src, ∃ value, decodeGPR s src = some value)
    (stack : ((s.regs.get? .x2).getD 0).toNat % 8 = 0)
    (cache : ((s.regs.get? .x18).getD 0).toNat % 8 = 0)
    (output : ((s.regs.get? .x20).getD 0).toNat % 8 = 0) :
    QueueWordRegisters s site := by
  have load2 (imm : BitVec 12) (dst : regidx) (h : (imm.signExtend 64).toNat % 8 = 0)
      (shape : site.scalar = .LOAD (imm, .Regidx 2, dst, false, 8)) :
      ∃ origin, decodeGPR s (.Regidx 2) = some origin ∧
        effectiveAddress s site = origin + imm.signExtend 64 ∧
        (origin + imm.signExtend 64).toNat % 8 = 0 := by
    obtain ⟨origin, known⟩ := present (.Regidx 2)
    have gpr : s.regs.get? .x2 = some origin := known
    refine ⟨origin, known, ?_, ?_⟩
    · simp [effectiveAddress, shape, gpr]
    · apply address_aligned _ h
      simpa only [gpr, Option.getD_some] using stack
  have load18 (imm : BitVec 12) (dst : regidx) (h : (imm.signExtend 64).toNat % 8 = 0)
      (shape : site.scalar = .LOAD (imm, .Regidx 18, dst, false, 8)) :
      ∃ origin, decodeGPR s (.Regidx 18) = some origin ∧
        effectiveAddress s site = origin + imm.signExtend 64 ∧
        (origin + imm.signExtend 64).toNat % 8 = 0 := by
    obtain ⟨origin, known⟩ := present (.Regidx 18)
    have gpr : s.regs.get? .x18 = some origin := known
    refine ⟨origin, known, ?_, ?_⟩
    · simp [effectiveAddress, shape, gpr]
    · apply address_aligned _ h
      simpa only [gpr, Option.getD_some] using cache
  have store2 (imm : BitVec 12) (src : regidx) (h : (imm.signExtend 64).toNat % 8 = 0)
      (shape : site.scalar = .STORE (imm, src, .Regidx 2, 8)) :
      ∃ origin value, decodeGPR s src = some value ∧ decodeGPR s (.Regidx 2) = some origin ∧
        effectiveAddress s site = origin + imm.signExtend 64 ∧
        (origin + imm.signExtend 64).toNat % 8 = 0 := by
    obtain ⟨origin, known⟩ := present (.Regidx 2)
    obtain ⟨value, read⟩ := present src
    have gpr : s.regs.get? .x2 = some origin := known
    refine ⟨origin, value, read, known, ?_, ?_⟩
    · simp [effectiveAddress, shape, gpr]
    · apply address_aligned _ h
      simpa only [gpr, Option.getD_some] using stack
  have store20 (imm : BitVec 12) (src : regidx) (h : (imm.signExtend 64).toNat % 8 = 0)
      (shape : site.scalar = .STORE (imm, src, .Regidx 20, 8)) :
      ∃ origin value, decodeGPR s src = some value ∧ decodeGPR s (.Regidx 20) = some origin ∧
        effectiveAddress s site = origin + imm.signExtend 64 ∧
        (origin + imm.signExtend 64).toNat % 8 = 0 := by
    obtain ⟨origin, known⟩ := present (.Regidx 20)
    obtain ⟨value, read⟩ := present src
    have gpr : s.regs.get? .x20 = some origin := known
    refine ⟨origin, value, read, known, ?_, ?_⟩
    · simp [effectiveAddress, shape, gpr]
    · apply address_aligned _ h
      simpa only [gpr, Option.getD_some] using output
  constructor
  · intro imm src dst eq
    simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at inside
    repeat' rcases inside with rfl | inside
    all_goals first
    | cases eq
      first | exact load2 _ _ (by decide +kernel) rfl | exact load18 _ _ (by decide +kernel) rfl
    | contradiction
  · intro imm src dst eq
    simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at inside
    repeat' rcases inside with rfl | inside
    all_goals first
    | cases eq
      first | exact store2 _ _ (by decide +kernel) rfl | exact store20 _ _ (by decide +kernel) rfl
    | contradiction

theorem queue_site_grant {p : Placement} {initial current : Machine} {actual : Nat}
    {base : Address} {site : Site}
    (entry : Entry p actual initial base) (inside : site ∈ sites) (regs : QueueWordRegisters current site)
    (safe : SafeWordEvents p initial base [observed current (base + BitVec.ofNat 64 site.offset) site]) :
    QueueSiteGrant p initial current base site := by
  have grant := safe _ (List.mem_singleton_self _ )
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro imm src dst eq
    obtain ⟨origin, source, addr, aligned⟩ := regs.load imm src dst eq
    refine ⟨origin, source, aligned, ?_⟩
    have acc : (observed current (base + BitVec.ofNat 64 site.offset) site).read =
        some (origin + imm.signExtend 64, 8) := by
      simp only [observed, observe, eq, addr]
      rfl
    exact fun i hi => (grant.2.1 _ 8 acc i hi).1
  · intro imm src dst eq
    obtain ⟨origin, value, source, target, addr, aligned⟩ := regs.store imm src dst eq
    refine ⟨origin, value, source, target, aligned, ?_⟩
    have acc : (observed current (base + BitVec.ofNat 64 site.offset) site).write =
        some (origin + imm.signExtend 64, 8) := by
      simp only [observed, observe, eq, addr]
      rfl
    exact fun i hi => (grant.2.2 _ 8 acc i hi).1
  · intro imm dst eq
    exact even_target entry.alignment site.offset (geometry inside).1 (jump_displacement inside eq)
  · intro imm a b kind eq
    exact even_target entry.alignment site.offset (geometry inside).1 (branch_displacement inside eq)

end Discv5.SendWhoareyou.RISCV64
