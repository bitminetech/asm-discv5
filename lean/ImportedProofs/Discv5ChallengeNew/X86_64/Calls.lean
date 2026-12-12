import ImportedProofs.Discv5ChallengeNew.X86_64.Code
import X86.Theorems

namespace Discv5.ChallengeNew.X86_64

open X86

/-- The CALL itself creates the child continuation in the caller's private stack. -/
def enterChild (s : Cpu) (destination : Val) : Cpu :=
  {s with
    mem := s.mem.writeSize .q (s.regs.rsp - 8#64) (s.rip + 5#64)
    regs := s.regs.set .rsp (s.regs.rsp - 8#64)
    rip := destination}

theorem retireCall {base destination : Val} {s : Cpu} {offset : Nat} {rel : Val}
    (listed : offset ∈ offsets) (fits : offset + 5 ≤ extent)
    (pc : s.rip = base + BitVec.ofNat 64 offset) (live : s.ms = none)
    (loaded : imageLoaded base s.mem) (target : canonical destination = true)
    (decoded : fetchAt offset = some ⟨.call (.rel rel), 5⟩)
    (resolved : base + BitVec.ofNat 64 offset + 5#64 + rel = destination) :
    fetch base s = some ⟨.call (.rel rel), 5⟩ ∧
    step ⟨.call (.rel rel), 5⟩ s = enterChild s destination := by
  refine ⟨fetch_at loaded pc listed fits decoded, ?_⟩
  have address : s.rip + 5#64 + rel = destination := pc.symm ▸ resolved
  rw [step_call_rel (len := 5) _ live (by simpa only [address] using target)]
  rw [enterChild, address]
  rfl

/-- Each displacement is fixed by the verified bytes. These are all outgoing
calls, including the second independent random draw. -/
theorem callTarget (base : Val) (offset : Nat)
    (site : offset ∈ [43, 61, 89, 110, 139, 166, 178, 204]) :
    ∃ rel destination, offset ∈ offsets ∧ offset + 5 ≤ extent ∧
      fetchAt offset = some ⟨.call (.rel rel), 5⟩ ∧
      base + BitVec.ofNat 64 offset + 5#64 + rel = destination ∧
      destination =
        (if offset = 89 ∨ offset = 166 then randomBase base
         else if offset = 178 then nodeFindBase base
         else if offset = 204 then storeBase base else copyBase base) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at site
  rcases site with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    simp only [copyBase, randomBase, nodeFindBase, storeBase] <;>
    refine ⟨_, _, by decide +kernel, by decide +kernel, by rfl, rfl, ?_⟩ <;>
    simp (config := {decide := true}) only [ite_true, ite_false] <;> bv_omega

end Discv5.ChallengeNew.X86_64
