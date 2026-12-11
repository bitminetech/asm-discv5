import ImportedProofs.Discv5RandomRISCV64.Image
import ImportedProofs.Discv5ReseedRISCV64.ObservedLocal

namespace Discv5.Random.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Encoding Site)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (WrapperFetchPermission)

set_option maxRecDepth 1000000
set_option maxHeartbeats 60000000
set_option linter.unusedSimpArgs false

def WrapperLoaded (which : LinkedImage) (base : Addr) (mem : Memory) : Prop :=
  ∀ i < (image which).length, mem.read8 (base + BitVec.ofNat 64 i) =
    (image which)[i]!

theorem word_in_linked_image {which : LinkedImage} {site : Site} (member : site ∈ sites which) :
    site.offset % 2 = 0 ∧ site.offset + 2 ≤ (image which).length ∧
    match site.encoding with
    | .compressed low =>
      isRVC low = true ∧
      (((image which)[site.offset+1]!).append ((image which)[site.offset]!)) = low
    | .base full =>
      site.offset + 4 ≤ (image which).length ∧
      isRVC (((image which)[site.offset+1]!).append ((image which)[site.offset]!)) = false ∧
      littleWord (fun off => (image which)[off]!) site.offset = full := by
  cases which <;>
    simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  repeat' rcases member with rfl | member
  all_goals
    simp only [Discv5.Bucket.RISCV64.storeSite, Discv5.Bucket.RISCV64.loadSite,
      Discv5.MsgFinish.RISCV64.moveSite, Discv5.MsgFinish.RISCV64.scalarSite, copyEdge, shaEdge, guard, clampBranch, loopBranch, subtractSite]
    decide +kernel

theorem fetchWord {which : LinkedImage} {site : Site} {base : Addr} {mem : Memory}
    (member : site ∈ sites which) (loaded : WrapperLoaded which base mem) :
    instructionBits mem (base + BitVec.ofNat 64 site.offset) =
      match site.encoding with
      | .compressed low => .F_RVC low
      | .base full => .F_Base full := by
  obtain ⟨_, fits, word⟩ := word_in_linked_image member
  have low : mem.read16 (base + BitVec.ofNat 64 site.offset) =
      (((image which)[site.offset+1]!).append ((image which)[site.offset]!)) := by
    unfold Arm64.Memory.read16
    rw [BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [loaded (site.offset+1) (by omega), loaded site.offset (by omega)]
    rfl
  cases shape : site.encoding with
  | compressed half =>
    rw [shape] at word
    obtain ⟨tag, bytes⟩ := word
    rw [instructionBits, low, bytes, tag, if_pos rfl]
  | base full =>
    rw [shape] at word
    obtain ⟨bound, tag, bytes⟩ := word
    have cell (j : Nat) (within : j < 4) :
        mem.read8 (base + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 j) =
        (image which)[site.offset+j]! := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact loaded _ (by omega)
    have word32 : mem.read32 (base + BitVec.ofNat 64 site.offset) =
        littleWord (fun off => (image which)[off]!) site.offset := by
      unfold Arm64.Memory.read32 littleWord
      exact congrArg₂ BitVec.append
        (congrArg₂ BitVec.append (congrArg₂ BitVec.append (cell 3 (by decide)) (cell 2 (by decide)))
          (cell 1 (by decide))) (cell 0 (by decide))
    rw [instructionBits, low, tag, if_neg Bool.false_ne_true, word32, bytes]

theorem site_fetch_extent {which : LinkedImage} {site : Site} (member : site ∈ sites which) :
    (site.offset % 4 = 0 → site.offset + 4 ≤ 156) := by
  cases which <;>
    simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  repeat' rcases member with rfl | member
  all_goals decide +kernel

/-- The final aligned compressed return fetches a word. The first two
bytes are the return instruction and the complete fetch granule is executable. -/
theorem localFetchPermissions {which : LinkedImage} {site : Site} {base : Addr} {s : CPU}
    (member : site ∈ sites which) (atSite : s.pc = base + BitVec.ofNat 64 site.offset)
    (fit : base.toNat + 156 ≤ 2^64) (alignment : base.toNat % 4 = 0)
    (loaded : WrapperLoaded which base s.mem)
    (executable : s.mem.canExec base 156 = true) :
    s.pc.toNat % 2 = 0 ∧ WrapperFetchPermission s := by
  obtain ⟨even, small, word⟩ := word_in_linked_image member
  rw [image_length] at small
  have off : site.offset < 2^64 := by omega
  have within : base.toNat + site.offset < 2^64 := by omega
  have pc : s.pc.toNat = base.toNat + site.offset := by
    rw [atSite, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt off, Nat.mod_eq_of_lt within]
  have span (i n : Nat) (extent : site.offset + i + n ≤ 156) :
      s.mem.canExec (s.pc + BitVec.ofNat 64 i) n = true := by
    apply (Crypto.ARM64.Imported.allPerm_true_iff _ (·.x) _ _).mpr
    intro j available
    rw [atSite, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
      ← Nat.add_assoc]
    exact (Crypto.ARM64.Imported.allPerm_true_iff _ (·.x) _ _).mp executable _ (by omega)
  refine ⟨by omega, ⟨?_, ?_, ?_⟩⟩
  · intro aligned
    rw [Discv5.RISCV64.LinuxRAM.word_aligned_of_toNat, decide_eq_true_eq, pc] at aligned
    have lim := site_fetch_extent member (by omega)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using span 0 4 (by omega)
  · intro _
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using span 0 2 (by omega)
  · intro _ long
    have lim : site.offset + 4 ≤ (image which).length := by
      cases enc : site.encoding with
      | base full =>
        rw [enc] at word
        exact word.1
      | compressed low =>
        have proof := fetchWord member loaded
        rw [← atSite, enc, instructionBits, long, if_neg Bool.false_ne_true] at proof
        cases proof
    rw [image_length] at lim
    exact span 2 2 (by omega)

end Discv5.Random.RISCV64
