import Models.Discv5EntrySetARM64

namespace Discv5.EntrySet.ARM64

open Arm64 Discv5.Baseline

theorem decode_image : arm64Words.map decode = instructions.map some := by decide +kernel

theorem fetch_image {base : Address} {m : Memory} (image : ImageLoaded base m) (i : Site) :
    (program base).fetchMem m (sitePC base i) = some instructions[i.val]! := by
  have decoded : ∀ j : Site, decode arm64Words[j.val]! = some instructions[j.val]! := by decide +kernel
  obtain ⟨aligned, executable, word⟩ := image i
  simpa only [Program.fetchMem, aligned, if_pos, executable, word] using decoded i

theorem shift_target (base : Address) : sitePC base 52 + (-5312#64) = copyPC base := by
  unfold sitePC copyPC
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem key_target (base : Address) : sitePC base 66 + (-5368#64) = copyPC base := by
  unfold sitePC copyPC
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem value_target (base : Address) : sitePC base 70 + (-5384#64) = copyPC base := by
  unfold sitePC copyPC
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

end Discv5.EntrySet.ARM64
