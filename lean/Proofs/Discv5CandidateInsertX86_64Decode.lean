import Models.Discv5CandidateInsertX86_64

namespace Discv5.CandidateInsert.X86_64
open X86

set_option maxRecDepth 2048 in
 theorem fetched {base : BitVec 64} {s : Cpu} (loaded : ImageLoaded base s.mem) (i : Site)
    (atPC : s.rip = sitePC base i) :
    fetch base s = decode (image.drop offsets[i.val]!) := by
  have geometry : offsets[i.val]! < 246 ∧ offsets[i.val]! ∈ offsets :=
    (by decide +kernel : ∀ site : Site, offsets[site.val]! < 246 ∧ offsets[site.val]! ∈ offsets) i
  unfold fetch
  rw [atPC, sitePC, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show offsets[i.val]! < 2^64 by have := geometry.1; omega), if_pos geometry.2, loaded]

theorem fetch_instruction {base : BitVec 64} {s : Cpu} (loaded : ImageLoaded base s.mem) (i : Site)
    (atPC : s.rip = sitePC base i) : fetch base s = some (instructionAt i) := by
  rw [fetched loaded i atPC, checked_decoding]

theorem Replay.append {base stop : BitVec 64} {s t u : Cpu} {a b : List Access}
    (first : Replay base stop s a t) (last : Replay base stop t b u) : Replay base stop s (a ++ b) u := by
  induction first with
  | done => exact last
  | next run inside op _ ih => exact .next run inside op (ih last)

end Discv5.CandidateInsert.X86_64
