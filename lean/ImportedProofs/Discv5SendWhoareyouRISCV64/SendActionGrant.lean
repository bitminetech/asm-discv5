import ImportedProofs.Discv5SendWhoareyouRISCV64.SendActionAlignment
import ImportedProofs.Discv5SendWhoareyouRISCV64.SendActionFetch

namespace Discv5.SendWhoareyou.RISCV64.NativeAction

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline (Address)
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement Access observe view)
open Discv5.RISCV64.LinuxRAM
open Discv5.Action.RISCV64
open Discv5.SendPacket.RISCV64 (actionPC action_entry actionStart)
open Discv5.SetEndpoint.RISCV64 (decodeGPR)
open Discv5.StoreBE.RISCV64 (patchRAM)
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite applyHistory applyPeer applyHistory_regs)

set_option maxRecDepth 17000
set_option maxHeartbeats 3800000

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


private def AddressReg (r : regidx) : Prop :=
  r = .Regidx 2 ∨ r = .Regidx 19 ∨ r = .Regidx 20 ∨ r = .Regidx 26

private theorem datum_known {s : Machine} {r : regidx} {v : Address}
    (valid : AddressReg r) (read : decodeGPR s r = some v) : datum s r = v := by
  rcases valid with rfl | rfl | rfl | rfl
  · change s.regs.get? .x2 = some v at read
    simp [datum, read]
  · change s.regs.get? .x19 = some v at read
    simp [datum, read]
  · change s.regs.get? .x20 = some v at read
    simp [datum, read]
  · change s.regs.get? .x26 = some v at read
    simp [datum, read]

private theorem valid_addr {site : Site} {imm : BitVec 12} {src dst : regidx}
    (inside : site ∈ sites)
    (opcode : site.scalar = .LOAD (imm, src, dst, false, 8) ∨ site.scalar = .STORE (imm, dst, src, 8)) :
    AddressReg src := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at inside
  repeat' rcases inside with rfl | inside
  all_goals rcases opcode with h | h <;> cases h
  all_goals simp [AddressReg]

theorem action_grant {p : Placement} {initial s : Machine} {actual : Nat}
    {root : Address} {site : Site}
    (entry : Discv5.SendPacket.RISCV64.Entry p actual initial root)
    (state : QueueState p initial s) (inside : site ∈ sites)
    (safe : Discv5.SendPacket.RISCV64.SafeWordEvents p initial root
      [observed s (actionPC root + BitVec.ofNat 64 site.offset) site])
    (align : WordEventAligned (observed s (actionPC root + BitVec.ofNat 64 site.offset) site)) :
    QueueSiteGrant p initial s (actionPC root) site := by
  have grant := safe _ (List.mem_singleton_self _)
  have code := (action_entry entry).alignment
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro imm src dst op
    obtain ⟨origin, source⟩ := state.present src
    have known := datum_known (valid_addr inside (.inl op)) source
    have read : (observed s (actionPC root + BitVec.ofNat 64 site.offset) site).read =
        some (origin + imm.signExtend 64, 8) := by
      simp only [observed, observe, effectiveAddress, op, known]
      rfl
    exact ⟨origin, source, align.1 _ _ read, fun i hi => (grant.2.1 _ _ read i hi).1⟩
  · intro imm src dst op
    obtain ⟨origin, target⟩ := state.present dst
    obtain ⟨value, source⟩ := state.present src
    have known := datum_known (valid_addr inside (.inr op)) target
    have write : (observed s (actionPC root + BitVec.ofNat 64 site.offset) site).write =
        some (origin + imm.signExtend 64, 8) := by
      simp only [observed, observe, effectiveAddress, op, known]
      rfl
    exact ⟨origin, value, source, target, align.2 _ _ write, fun i hi => (grant.2.2 _ _ write i hi).1⟩
  · intro imm dst eq
    exact even_target code site.offset (geometry inside).1 (jump_displacement inside eq)
  · intro imm a b kind eq
    exact even_target code site.offset (geometry inside).1 (branch_displacement inside eq)

end Discv5.SendWhoareyou.RISCV64.NativeAction
