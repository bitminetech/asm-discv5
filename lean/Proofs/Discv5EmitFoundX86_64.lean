import Models.Discv5EmitFoundX86_64

namespace Discv5.EmitFound.X86_64
open X86 Discv5.Baseline

theorem checked_decoding (i : Site) :
    decode (image.drop offsets[i]!) = some instructions[i]! :=
  (by decide +kernel : ∀ site : Site, decode (image.drop offsets[site]!) = some instructions[site]!) i

theorem fetched {base : Address} {s : Cpu} (loaded : ImageLoaded base s.mem) (i : Site)
    (atPC : s.rip = sitePC base i) : fetch base s = some instructions[i]! := by
  have geometry : offsets[i]! < 116 ∧ offsets[i]! ∈ offsets :=
    (by decide +kernel : ∀ site : Site, offsets[site]! < 116 ∧ offsets[site]! ∈ offsets) i
  unfold fetch
  rw [atPC, sitePC, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show offsets[i]! < 2^64 by have := geometry.1; omega), if_pos geometry.2, loaded]
  exact checked_decoding i

theorem action_target (base : Address) : sitePC base 13 + 5#64 + (-3758#64) = actionPC base := by
  rw [sitePC, actionPC, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]
  rfl

theorem id_target (base : Address) : sitePC base 21 + 5#64 + (-10273#64) = copyPC base := by
  rw [sitePC, copyPC, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]
  rfl

theorem copy_target (base : Address) : sitePC base 26 + 5#64 + (-10293#64) = copyPC base := by
  rw [sitePC, copyPC, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]
  rfl

end Discv5.EmitFound.X86_64
