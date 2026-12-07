import Models.Discv5WakeupX86_64

namespace Discv5.Wakeup.X86_64

open X86 Discv5.Baseline

theorem decoding (i : Site) :
    decode (image.drop offsets[i.val]!) = some instructions[i.val]! :=
  (by decide +kernel : ∀ j : Site, decode (image.drop offsets[j.val]!) = some instructions[j.val]!) i

theorem fetched {base : Address} {s : Cpu} (loaded : ImageLoaded base s.mem) (i : Site)
    (pc : s.rip = sitePC base i) : fetch base s = some instructions[i.val]! := by
  have layout : offsets[i.val]! < 133 ∧ offsets[i.val]! ∈ offsets :=
    (by decide +kernel : ∀ j : Site, offsets[j.val]! < 133 ∧ offsets[j.val]! ∈ offsets) i
  unfold fetch
  rw [pc, sitePC, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by have := layout.1; omega), if_pos layout.2, loaded]
  exact decoding i

theorem action_target (base : Address) :
    sitePC base 28 + 5#64 + (-10893#64) = actionPC base := by
  rw [sitePC, actionPC, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]
  rfl

end Discv5.Wakeup.X86_64
