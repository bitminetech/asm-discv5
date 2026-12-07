import Models.Discv5WakeupARM64

namespace Discv5.Wakeup.ARM64

open Arm64 Discv5.Baseline
open Discv5.Action.ARM64 (sitePC)

theorem decode_image : arm64Words.map decode = instructions.map some := by decide +kernel

theorem fetch_image {base : Address} {m : Memory} (image : ImageLoaded base m) (i : Site) :
    (program base).fetchMem m (sitePC base i) = some instructions[i.val]! := by
  have decoded : ∀ j : Site, decode arm64Words[j.val]! = some instructions[j.val]! := by decide +kernel
  obtain ⟨aligned, executable, word⟩ := image i
  simpa only [Program.fetchMem, aligned, if_pos, executable, word] using decoded i

theorem action_target (base : Address) : sitePC base 31 + (-12316#64) = actionPC base := by
  unfold sitePC actionPC
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

end Discv5.Wakeup.ARM64
