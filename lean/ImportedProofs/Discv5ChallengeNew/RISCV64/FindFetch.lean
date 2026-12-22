import ImportedProofs.Discv5ChallengeNew.RISCV64.FindCommute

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


private theorem child_frame {p : Placement} {s t u : Machine} (frame : Frame p s t)
    (keeps : Discv5.Model.ByteEqual.RISCV64.Preserves t u) : Frame p s u := by
  have saved : Kept t u := by
    refine ⟨?_, keeps.tags, keeps.output, keeps.counter, keeps.choice⟩
    intro r fixed
    apply keeps.registers
    cases r <;> simp_all only [volatile, Discv5.Model.ByteEqual.RISCV64.writable, Bool.true_eq_false]
  refine ⟨⟨frame.stable.1.trans saved, frame.stable.2.trans (.same keeps.memory)⟩, ?_⟩
  intro addr outside
  rw [keeps.memory]
  exact frame.outside addr outside


theorem find_child_base {p : Placement} {initial : Machine} {base : Address}
    (entry : Discv5.NodeFind.RISCV64.Entry p initial base) : (target base).toNat % 4 = 0 := by
    change (base - 6832#64).toNat % 4 = 0
    rw [BitVec.toNat_sub_of_le entry.calleeBelow, show (6832#64).toNat = 6832 from rfl]
    have low := entry.calleeBelow
    have align := entry.alignment
    omega

theorem find_child_fetch {p : Placement} {initial child : Machine} {base : Address}
    (entry : Discv5.NodeFind.RISCV64.Entry p initial base) (frame : Frame p initial child)
    {site : Discv5.LoadBE.RISCV64.Site} (member : site ∈ Discv5.Model.ByteEqual.RISCV64.sites)
    (pc : child.regs.get? .PC = some (target base + BitVec.ofNat 64 site.offset)) :
    (fetch ()).run child = .ok (Discv5.Model.ByteEqual.RISCV64.fetchResult site.encoding) child := by
  have loans {addr : Address} (read : (needleLoan initial).Contains addr ∨ (needleLoan initial).Contains addr) :
      DataBytes p initial addr := .inr (read.elim id id)
  have still {s : Machine} (safe : Discv5.Model.ByteEqual.RISCV64.Preserves child s) : Stable p initial s :=
    (child_frame frame safe).stable
  have sameView {s : Machine} (safe : Discv5.Model.ByteEqual.RISCV64.Preserves child s) :
      view p s = view p child := by
    unfold view
    rw [safe.memory]
  have status : ∃ ms, child.regs.get? .mstatus = some ms ∧ _get_Mstatus_MPRV ms = 0#1 := by
    obtain ⟨ms, _, value, mprv, _⟩ := entry.platform.dataProfile child frame.stable
    exact ⟨ms, value, mprv⟩
  have boundary : Discv5.Model.ByteEqual.RISCV64.LinuxBoundary (view p child) child (calleeCode base)
      (needleLoan initial) (needleLoan initial) := by
    refine ⟨(frame.stable.1.registers .cur_privilege rfl).trans entry.platform.user, ?_, ?_, ?_, ?_, status, ?_, ?_, ?_⟩
    · intro s safe
      exact entry.platform.profile s (still safe)
    · intro s safe addr width form span _
      rw [← sameView safe]
      exact (entry.platform.fetchRam s (still safe) addr width form (.inr span)).ordinary
    · intro s safe addr input
      rw [← sameView safe]
      exact (entry.platform.bytesRam s (still safe) addr (loans input)).ordinary
    · intro s safe addr input
      exact entry.platform.readAddress s (still safe) addr (.inl (.inr (loans input)))
    · intro s safe
      obtain ⟨_, mode, _, _, proof⟩ := entry.platform.dataProfile s (still safe)
      exact ⟨mode, proof⟩
    · intro addr hit
      exact entry.platform.execGrant addr (.inr hit)
    · intro addr hit
      exact entry.platform.readGrant addr (.inl (.inr (loans hit)))
  have aligned := find_child_base entry
  apply Discv5.Model.ByteEqual.RISCV64.fetch_site boundary _ entry.calleeValid
    (by omega) (.refl child) member pc
  intro i within
  have h := Discv5.Model.ByteEqual.RISCV64.region_contains_offset _ entry.calleeValid i
    (show i < (calleeCode base).size by change i < 34 at within; change i < 36; omega)
  exact (code_unchanged entry frame (.inr h)).trans (entry.calleeLoaded i within)

theorem find_scalar {site : Site} (inside : site ∈ Discv5.NodeFind.RISCV64.sites) :
    Discv5.NodeFind.RISCV64.retireDecoded site.encoding.width site.instr =
      findRetire site.encoding.width site.scalar := by
  simp only [Discv5.NodeFind.RISCV64.sites, List.mem_cons, List.not_mem_nil, or_false] at inside
  repeat' rcases inside with rfl | inside
  all_goals rfl

theorem compare_scalar {site : Discv5.LoadBE.RISCV64.Site}
    (inside : site ∈ Discv5.Model.ByteEqual.RISCV64.sites) :
    Discv5.Model.ByteEqual.RISCV64.retireDecoded site.encoding.width site.instr =
      findRetire site.encoding.width site.scalar := by
  simp only [Discv5.Model.ByteEqual.RISCV64.sites, List.mem_cons, List.not_mem_nil, or_false] at inside
  repeat' rcases inside with rfl | inside
  all_goals rfl

end Discv5.ChallengeNew.RISCV64
