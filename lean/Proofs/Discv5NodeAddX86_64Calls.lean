import Models.Discv5NodeAddX86_64Boundary
import Proofs.Discv5NodeAddX86_64Image

namespace Discv5.NodeAdd.X86_64
open X86
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

/-- Check the actual encoded CALL and its target for every caller site,
including the absence of unregistered CALL instructions. -/
def callSiteMatches (site : Site) : Bool :=
  let offset := offsets[site.val]!
  let instruction := instructionAt site
  match childAtOffset offset, instruction.op with
  | some child, .call (.rel displacement) =>
    BitVec.ofNat 64 offset + BitVec.ofNat 64 instruction.len + displacement == -childOffset child
  | none, .call _ => false
  | none, _ => true
  | some _, _ => false

theorem every_call_site_exact : ∀ site : Site, callSiteMatches site = true := by
  decide +kernel

end Discv5.NodeAdd.X86_64

namespace Discv5.NodeAdd.X86_64
open X86

theorem linked_fetch_site (base : Val) (s : Cpu) (i : Site)
    (loaded : ImageLoaded base s.mem) (here : s.rip = sitePC base i) :
    linkedFetch base s = some (instructionAt i) := by
  simp [linkedFetch, fetch_site base s i loaded here]

theorem Replay.append {base stop : Val} {s u t : Cpu} {head tail : List Access}
    (first : Replay base stop s head u) (second : Replay base stop u tail t) :
    Replay base stop s (head ++ tail) t := by
  induction first with
  | done => exact second
  | next live inside fetched _ ih => exact .next live inside fetched (ih second)

theorem Replay.prefix {base stop : Val} {s u t : Cpu} {whole head : List Access}
    (complete : Replay base stop s whole t) (returned : t.rip = stop)
    (segment : Replay base stop s head u) :
    ∃ tail, whole = head ++ tail ∧ Replay base stop u tail t := by
  induction complete generalizing u head with
  | done =>
    cases segment with
    | done => exact ⟨[],rfl,.done _⟩
    | next _ inside _ _ => exact (inside returned).elim
  | next live inside fetch rest ih =>
    cases segment with
    | done => exact ⟨_,rfl,.next live inside fetch rest⟩
    | next _ _ other tail =>
      cases Option.some.inj (fetch.symm.trans other)
      obtain ⟨suffix,eq,replay⟩ := ih returned tail
      exact ⟨suffix,congrArg (List.cons _) eq,replay⟩

end Discv5.NodeAdd.X86_64
