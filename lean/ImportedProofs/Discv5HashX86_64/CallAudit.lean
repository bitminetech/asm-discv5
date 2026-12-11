import ImportedProofs.Discv5HashX86_64.PrefixAudit

namespace Discv5.Hash.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxRecDepth 32768
set_option maxHeartbeats 2500000

def digestCallEvent (base sha keccak frame choice : Val) : Event :=
  let off : Nat := if choice = 0#64 then 69 else 76
  let target := if choice = 0#64 then sha else keccak
  (base + BitVec.ofNat 64 off,
    ⟨.call (.rel (target - (base + BitVec.ofNat 64 (off + 5)))), 5⟩,
    [⟨true, frame - 8#64, 8⟩])

theorem audited_call {base sha keccak : Val} {shaWord keccakWord : UInt32}
    {s prepared : Cpu} {n : Nat} {authority : Authority}
    (entry : Entry base sha keccak shaWord keccakWord s n authority)
    (ready : Prepared base shaWord keccakWord s prepared n) :
    let event := digestCallEvent base sha keccak (localBase s) (s.regs.get .rcx)
    LocalPath base prepared [event] (childState base prepared sha keccak) ∧
      AllowedEvent (scope s n base sha keccak) event := by
  let delta := digestTarget prepared sha keccak - (base + BitVec.ofNat 64 (resumeOffset prepared))
  let i : Instr := ⟨.call (.rel delta), 5⟩
  have site : callOffset prepared ∈ offsets ∧ callOffset prepared < extent := by
    by_cases choice : selector prepared = 0#64
    · simp [callOffset, choice, extent, offsets]
    · simp [callOffset, choice, extent, offsets]
  have edge : decode (image shaWord keccakWord) (callOffset prepared) = some i := by
    by_cases choice : selector prepared = 0#64
    · simpa only [i, delta, callOffset, resumeOffset, digestTarget, if_pos choice] using entry.linked.shaCall
    · simpa only [i, delta, callOffset, resumeOffset, digestTarget, if_neg choice] using entry.linked.keccakCall
  have fetched := (fetched_at site.1 site.2 ready.atCall ready.code).trans edge
  have canonicalTarget : canonical (digestTarget prepared sha keccak) = true := by
    by_cases choice : selector prepared = 0#64
    · simpa only [digestTarget, if_pos choice] using sha_pointer entry.regions
    · simpa only [digestTarget, if_neg choice] using keccak_pointer entry.regions
  obtain ⟨j, jFetched, step⟩ := fetched_digest_entry base sha keccak shaWord keccakWord prepared
    ready.live ready.atCall canonicalTarget entry.linked ready.code
  have eq : j = i := Option.some.inj (jFetched.symm.trans fetched)
  subst j
  have report : accesses i prepared = some [⟨true, localBase s - 8#64, 8⟩] := by
    simp only [i, accesses, ready.stack]
  have path : LocalPath base prepared [(prepared.rip, i, [⟨true, localBase s - 8#64, 8⟩])]
      (childState base prepared sha keccak) :=
    .step ready.live ready.forward (.call ⟨delta, rfl⟩) fetched report (step.symm ▸ .done _)
  have eventShape : (prepared.rip, i, [({write := true, address := localBase s - 8#64, bytes := 8} :
      Crypto.ARM64.Imported.DataAccess)]) = digestCallEvent base sha keccak (localBase s) (s.regs.get .rcx) := by
    rw [ready.atCall]
    simp only [digestCallEvent, i, delta, callOffset, resumeOffset, digestTarget, ready.choice]
  rw [← eventShape]
  refine ⟨path, ?_⟩
  rw [ready.atCall]
  apply owned_event
  · intro k within
    have fit : callOffset prepared + i.len ≤ extent := by
      by_cases choice : selector prepared = 0#64
      · simp [callOffset, choice, i, extent]
      · simp [callOffset, choice, i, extent]
    exact site_grant entry.regions fit within
  · rintro p ⟨a, member, direction, _⟩
    obtain rfl := List.mem_singleton.mp member
    contradiction
  · rintro p ⟨a, member, _, k, within, eq⟩
    obtain rfl := List.mem_singleton.mp member
    rw [eq]
    left
    have ⟨valid, _, _⟩ := childFrame s entry.regions.stackBelow (by decide : 0 ≤ 504)
    have contained : (⟨localBase s - 8#64 - BitVec.ofNat 64 0, 0+8⟩ : Region).Contains
        (localBase s - 8#64 + BitVec.ofNat 64 k) := by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] using
        caller_region_contains_offset _ valid k within
    have bounds := child_frame_end (by decide : 0 ≤ 504) entry.regions.stackBelow _ contained
    exact ⟨bounds.1, Nat.lt_of_lt_of_le bounds.2 (Nat.add_le_add_left (by decide : 512 ≤ 904) _)⟩

end Discv5.Hash.X86_64
