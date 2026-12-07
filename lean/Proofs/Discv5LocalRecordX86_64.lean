import Models.Discv5LocalRecordX86_64

namespace Discv5.LocalRecord.X86_64

open X86 Discv5.Baseline

theorem decoding (i : Site) :
    decode (image.drop offsets[i]!) = some instructions[i]! :=
  (by decide +kernel : ∀ j : Site, decode (image.drop offsets[j]!) = some instructions[j]!) i

theorem fetched {base : Address} {s : Cpu} (loaded : ImageLoaded base s.mem) (i : Site)
    (pc : s.rip = sitePC base i) : fetch base s = some instructions[i]! := by
  have bounds : offsets[i]! < 95 ∧ offsets[i]! ∈ offsets :=
    (by decide +kernel : ∀ j : Site, offsets[j]! < 95 ∧ offsets[j]! ∈ offsets) i
  unfold fetch
  rw [pc, sitePC, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show offsets[i]! < 2^64 by have := bounds.1; omega), if_pos bounds.2, loaded]
  exact decoding i

theorem copy_target (base : Address) : sitePC base 21 + 5#64 + (-2606#64) = copyPC base := by
  unfold sitePC copyPC
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]
  rfl

theorem Replay.append {base stop : Address} {a b c : Cpu} {left right : List Access}
    (head : Replay base stop a left b) (tail : Replay base stop b right c) :
    Replay base stop a (left ++ right) c := by
  induction head with
  | done => exact tail
  | next live before decode _ ih => exact .next live before decode (ih tail)

end Discv5.LocalRecord.X86_64
