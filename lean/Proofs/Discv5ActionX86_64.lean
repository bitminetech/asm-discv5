import Models.Discv5ActionX86_64

namespace Discv5.Action.X86_64

open X86 Discv5.Baseline

theorem checked_decoding (i : Fin 35) :
    decode (image.drop offsets[i]!) = some instructions[i]! :=
  (by decide +kernel : ∀ site : Fin 35, decode (image.drop offsets[site]!) = some instructions[site]!) i

theorem target_at_call (base : Address) : base + 69#64 + 5#64 + (-6538#64) = target base := by
  rw [target, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]
  rfl

theorem resume_at_call (base : Address) : base + 69#64 + 5#64 = resume base := by
  rw [resume, BitVec.add_assoc]
  rfl

theorem branch_at_capacity (base : Address) : base + 48#64 + 2#64 + 35#64 = base + 85#64 := by
  rw [BitVec.add_assoc, BitVec.add_assoc]
  rfl

theorem fetched {base : Address} {s : Cpu} (loaded : ImageLoaded base s.mem) (i : Fin 35)
    (atPC : s.rip = base + BitVec.ofNat 64 offsets[i]!) : fetch base s = some instructions[i]! := by
  have geometry : offsets[i]! < 100 ∧ offsets[i]! ∈ offsets :=
    (by decide +kernel : ∀ site : Fin 35, offsets[site]! < 100 ∧ offsets[site]! ∈ offsets) i
  unfold fetch
  rw [atPC, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show offsets[i]! < 2^64 by have := geometry.1; omega), if_pos geometry.2, loaded]
  exact checked_decoding i

end Discv5.Action.X86_64
