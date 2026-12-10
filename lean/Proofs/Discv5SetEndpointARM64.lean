import Models.Discv5SetEndpointARM64

namespace Discv5.SetEndpoint.ARM64
open Arm64 Discv5.Baseline

theorem decode_image : words.map decode = instructions.map some := by decide +kernel

theorem fetch_image {base : Address} {m : Memory} (loaded : ImageLoaded base m) (i : Site) :
    (program base).fetchMem m (sitePC base i) = some instructions[i.val]! := by
  have decoded : ∀ j : Site, decode words[j.val]! = some instructions[j.val]! := by decide +kernel
  obtain ⟨aligned, executable, word⟩ := loaded i
  simpa only [Program.fetchMem, aligned, if_pos, executable, word] using decoded i

theorem entry_calls (base : Address) :
    sitePC base 18 + (-728#64) = entrySetPC base ∧
    sitePC base 30 + (-776#64) = entrySetPC base ∧
    sitePC base 49 + (-852#64) = entrySetPC base := by
  simp only [sitePC, entrySetPC,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  exact ⟨rfl,rfl,rfl⟩

theorem store_call (base : Address) : sitePC base 43 + (-5692#64) = storeBEPC base := by
  unfold sitePC storeBEPC
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

end Discv5.SetEndpoint.ARM64
