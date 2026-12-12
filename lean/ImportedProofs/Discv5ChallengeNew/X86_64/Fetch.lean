import ImportedProofs.Discv5ChallengeNew.X86_64.Schedule

namespace Discv5.ChallengeNew.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)

private theorem inside {r : Region} {pc : Val} (valid : r.Valid)
    (bound : (pc - r.base).toNat < r.bytes) : r.Contains pc := by
  have h := caller_region_contains_offset r valid (pc - r.base).toNat bound
  rw [show r.base + BitVec.ofNat 64 (pc - r.base).toNat = pc by
    rw [show BitVec.ofNat 64 (pc - r.base).toNat = pc - r.base by bv_omega]
    bv_omega] at h
  exact h

theorem wrapper_location {s v : Cpu} {sha d a} {i : Instr} (entry : Entry s sha d a)
    (got : fetch s.rip v = some i) : (Region.mk s.rip extent).Contains v.rip := by
  have valid := entry.codeValid ⟨s.rip, extent⟩ (by simp [codeRegions])
  apply inside valid
  change (v.rip - s.rip).toNat < extent
  unfold fetch at got
  dsimp only at got
  split at got
  · have small : ∀ j ∈ offsets, j < extent := by decide +kernel
    exact small _ (by assumption)
  · contradiction

theorem copy_location {s v : Cpu} {sha d a} {i : Instr} (entry : Entry s sha d a)
    (got : Copy.X86_64.fetch (copyBase s.rip) v = some i) :
    (Region.mk (copyBase s.rip) Copy.Image.x86_64.length).Contains v.rip := by
  have valid := entry.codeValid ⟨copyBase s.rip, Copy.Image.x86_64.length⟩ (by simp [codeRegions])
  apply inside valid
  change (v.rip - copyBase s.rip).toNat < Copy.Image.x86_64.length
  unfold Copy.X86_64.fetch at got
  dsimp only at got
  split at got
  · have small : ∀ j ∈ Copy.X86_64.offsets, j < Copy.Image.x86_64.length := by decide +kernel
    exact small _ (by assumption)
  · contradiction

theorem random_location {s v : Cpu} {sha d a} {i : Instr} (entry : Entry s sha d a)
    (got : Random.X86_64.fetch (randomBase s.rip) d v = some i) :
    (Random.X86_64.program (randomBase s.rip)).Contains v.rip := by
  have valid := entry.codeValid (Random.X86_64.program (randomBase s.rip)) (by simp [codeRegions])
  apply inside valid
  change (v.rip - randomBase s.rip).toNat < Random.X86_64.extent
  have chosen : (v.rip - randomBase s.rip).toNat ∈ Random.X86_64.offsets := by
    by_contra absent
    unfold Random.X86_64.fetch at got
    dsimp only at got
    simp only [absent, guard_false] at got
    cases got
  have small : ∀ j ∈ Random.X86_64.offsets, j < Random.X86_64.extent := by decide +kernel
  exact small _ chosen

theorem store_location {s v : Cpu} {sha d a} {i : Instr} (entry : Entry s sha d a)
    (got : StoreBE.X86_64.fetch (storeBase s.rip) v = some i) :
    (Region.mk (storeBase s.rip) 31).Contains v.rip := by
  have valid := entry.codeValid ⟨storeBase s.rip, 31⟩ (by simp [codeRegions])
  apply inside valid
  change (v.rip - storeBase s.rip).toNat < 31
  by_contra! outside
  have drop : (StoreBE.X86_64.memoryImage (storeBase s.rip) v.mem).drop
      (v.rip - storeBase s.rip).toNat = [] :=
    List.drop_eq_nil_of_le (by simpa [StoreBE.X86_64.memoryImage] using outside)
  unfold StoreBE.X86_64.fetch at got
  rw [drop] at got
  cases got

theorem find_location {s v : Cpu} {sha d a} {i : Instr} (entry : Entry s sha d a)
    (got : NodeFind.X86_64.fetch (nodeFindBase s.rip) v = some i) :
    (Region.mk (nodeFindBase s.rip) NodeFind.Image.x86_64.length).Contains v.rip ∨
    (Region.mk (NodeFind.X86_64.target (nodeFindBase s.rip))
      Discv5.Model.ByteEqual.Image.x86_64Bytes.length).Contains v.rip := by
  unfold NodeFind.X86_64.fetch at got
  dsimp only at got
  split at got
  · exact .inl (inside (entry.codeValid _ (by simp [codeRegions])) (by assumption))
  · right
    let base := NodeFind.X86_64.target (nodeFindBase s.rip)
    have valid : (Region.mk base Discv5.Model.ByteEqual.Image.x86_64Bytes.length).Valid :=
      entry.codeValid _ (by simp [codeRegions, base])
    apply inside valid
    change (v.rip - base).toNat < Discv5.Model.ByteEqual.Image.x86_64Bytes.length
    obtain ⟨site, selected, _⟩ := Option.bind_eq_some_iff.mp got
    change (List.finRange 14).find?
      (fun site => Discv5.Model.ByteEqual.X86_64.offsets[site.val]! == (v.rip - base).toNat) =
      some site at selected
    have location : Discv5.Model.ByteEqual.X86_64.offsets[site.val]! = (v.rip - base).toNat :=
      by
      have found := List.find?_some selected
      exact beq_iff_eq.mp found
    have small : ∀ j : Fin 14, Discv5.Model.ByteEqual.X86_64.offsets[j.val]! <
        Discv5.Model.ByteEqual.Image.x86_64Bytes.length := by decide +kernel
    simpa only [location] using small site

theorem sha_location {s v : Cpu} {sha d a} {i : Instr} (entry : Entry s sha d a)
    (got : Crypto.X86_64.fetch sha v = some i) : (Crypto.X86_64.imageRegion sha).Contains v.rip := by
  apply inside (entry.codeValid _ (by simp [codeRegions]))
  have inCode : (v.rip - sha).toNat < Crypto.X86_64.codeEnd := by
    by_contra absent
    unfold Crypto.X86_64.fetch at got
    dsimp only at got
    simp only [absent, guard_false] at got
    cases got
  have inImage : Crypto.X86_64.codeEnd ≤ Crypto.X86_64.image.size := by decide +kernel
  change (v.rip - sha).toNat < Crypto.X86_64.image.size
  omega

end Discv5.ChallengeNew.X86_64
