import ImportedProofs.Discv5ChallengeNew.RISCV64.FindShape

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


open Discv5.NodeFind.RISCV64.FindTrace (Precise)

def ReadsOperand (s : Machine) (op : instruction) (e : Discv5.NodeFind.RISCV64.Access) : Prop :=
  match op with
  | .LOAD (imm, src, _, _, width) =>
    e.read = some ((decodeGPR s src).getD 0 + imm.signExtend 64, width)
  | .STORE (imm, _, dst, width) =>
    e.write = some ((decodeGPR s dst).getD 0 + imm.signExtend 64, width)
  | _ => True

theorem find_operand (s : Machine) (pc : Address) {site : Site}
    (member : site ∈ Discv5.NodeFind.RISCV64.sites) :
    ReadsOperand s site.scalar (Discv5.NodeFind.RISCV64.observed s pc site) := by
  simp only [Discv5.NodeFind.RISCV64.sites, List.mem_cons, List.not_mem_nil, or_false] at member
  repeat' rcases member with rfl | member
  all_goals first | rfl | exact True.intro

theorem compare_operand (s : Machine) (base : Address) {site : Discv5.LoadBE.RISCV64.Site}
    (member : site ∈ Discv5.Model.ByteEqual.RISCV64.sites) :
    ReadsOperand s site.scalar (childAccess (Discv5.Model.ByteEqual.RISCV64.observe base site s)) := by
  simp only [Discv5.Model.ByteEqual.RISCV64.sites, List.mem_cons, List.not_mem_nil, or_false] at member
  repeat' rcases member with rfl | member
  all_goals first | exact True.intro | skip
  · change some (Discv5.Model.ByteEqual.RISCV64.left s, 1) =
      some (Discv5.Model.ByteEqual.RISCV64.left s + 0#64, 1)
    rw [BitVec.add_zero]
  · change some (Discv5.Model.ByteEqual.RISCV64.right s, 1) =
      some (Discv5.Model.ByteEqual.RISCV64.right s + 0#64, 1)
    rw [BitVec.add_zero]

theorem FindState.operands {p : Placement} {initial s : Machine} {op : instruction}
    {e : Discv5.NodeFind.RISCV64.Access} (state : FindState p initial s)
    (observes : ReadsOperand s op e) (precise : Precise p initial e) :
    FindMemory p initial s op := by
  constructor
  · intro imm src dst eq
    subst op
    obtain ⟨x, reg⟩ := state.present src
    change e.read = some ((decodeGPR s src).getD 0 + imm.signExtend 64, 8) at observes
    rw [reg, Option.getD_some] at observes
    rcases precise.1 _ _ observes with ⟨h, _⟩ | ⟨_, aligned, region⟩
    · contradiction
    exact ⟨x, reg, aligned, region⟩
  · intro imm src dst eq
    subst op
    obtain ⟨x, reg⟩ := state.present src
    change e.read = some ((decodeGPR s src).getD 0 + imm.signExtend 64, 1) at observes
    rw [reg, Option.getD_some] at observes
    rcases precise.1 _ _ observes with ⟨_, region⟩ | ⟨h, _⟩
    · exact ⟨x, reg, region⟩
    contradiction
  · intro imm src dst eq
    subst op
    obtain ⟨x, reg⟩ := state.present dst
    obtain ⟨v, val⟩ := state.present src
    change e.write = some ((decodeGPR s dst).getD 0 + imm.signExtend 64, 8) at observes
    rw [reg, Option.getD_some] at observes
    exact ⟨x, v, val, reg, (precise.2 _ _ observes).2⟩

end Discv5.ChallengeNew.RISCV64
