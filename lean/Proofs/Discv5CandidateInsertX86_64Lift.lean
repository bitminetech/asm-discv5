import Proofs.Discv5CandidateInsertX86_64Native

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline

/-- Lift a checked candidate-find trace once caller-image separation and observation
agreement have been established for its fetched instructions. -/
theorem liftFind {base stop : Address} {s t : Cpu} {trace : List Access}
    (outside : ∀ u i, Discv5.CandidateFind.X86_64.fetch (findPC base) u = some i → fetch base u = none)
    (observations : ∀ u i, Discv5.CandidateFind.X86_64.fetch (findPC base) u = some i →
      observe u i = Discv5.CandidateFind.X86_64.observe u i)
    (h : Discv5.CandidateFind.X86_64.Replay (findPC base) stop s trace t) :
    NativeTrace base stop s trace t := by
  induction h with
  | done => exact .done _
  | next live running fetched rest ih =>
    rw [← observations _ _ fetched]
    apply NativeTrace.next running live ?_ ih
    simp [nativeFetch, outside _ _ fetched, fetched]

end Discv5.CandidateInsert.X86_64
