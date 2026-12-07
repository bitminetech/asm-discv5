import Models.Discv5EmitDoneX86_64

namespace Discv5.EmitDone.X86_64

open X86 Discv5.Baseline

theorem checked_decoding (i : Site) :
    decode (x86Image.drop offsets[i]!) = some instructions[i]! :=
  (by decide +kernel : ∀ site : Site, decode (x86Image.drop offsets[site]!) = some instructions[site]!) i

theorem fetched {base : Address} {s : Cpu} (loaded : ImageLoaded base s.mem) (i : Site)
    (atPC : s.rip = sitePC base i) : fetch base s = some instructions[i]! := by
  have geometry : offsets[i]! < 79 ∧ offsets[i]! ∈ offsets :=
    (by decide +kernel : ∀ site : Site, offsets[site]! < 79 ∧ offsets[site]! ∈ offsets) i
  unfold fetch
  rw [atPC, sitePC, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show offsets[i]! < 2^64 by have := geometry.1; omega), if_pos geometry.2, loaded]
  exact checked_decoding i

theorem action_target (base : Address) : sitePC base 12 + 5#64 + (-3878#64) = actionPC base := by
  rw [sitePC, actionPC, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]
  rfl

theorem copy_target (base : Address) : sitePC base 19 + 5#64 + (-10384#64) = copyPC base := by
  rw [sitePC, copyPC, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]
  rfl

end Discv5.EmitDone.X86_64
