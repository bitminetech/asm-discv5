import Proofs.Discv5CandidateInsertRISCV64Native

namespace Discv5.CandidateInsert.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine link)

private theorem equal_code {base : Address} {s t : Machine}
    {trace : List Discv5.Model.ByteEqual.RISCV64.Observation}
    (run : Discv5.Model.ByteEqual.RISCV64.Replay base s trace t) :
    ∀ e ∈ trace, ∃ off < 36, e.pc = base + BitVec.ofNat 64 off := by
  induction run with
  | done => simp
  | next site member pc fetched decoded retired rest ih =>
    intro e inside
    simp only [List.mem_cons] at inside
    rcases inside with rfl | inside
    · refine ⟨site.offset, ?_, rfl⟩
      have h := (Discv5.Model.ByteEqual.RISCV64.site_bounds member).1
      change site.offset + 4 ≤ 36 at h
      omega
    · exact ih e inside

private theorem closer_code {base : Address} {s t : Machine}
    {trace : List Discv5.Model.Closer.RISCV64.Observation}
    (run : Discv5.Model.Closer.RISCV64.Replay base s trace t) :
    ∀ e ∈ trace, ∃ off < 60, e.pc = base + BitVec.ofNat 64 off := by
  induction run with
  | done => simp
  | next site member pc fetched decoded retired rest ih =>
    intro e inside
    simp only [List.mem_cons] at inside
    rcases inside with rfl | inside
    · refine ⟨site.offset, ?_, rfl⟩
      have h := (Discv5.Model.Closer.RISCV64.site_bounds member).1
      change site.offset + 4 ≤ 60 at h
      omega
    · exact ih e inside

private theorem copy_code {base : Address} {s t : Machine}
    {trace : List Discv5.Copy.RISCV64.Access}
    (run : Discv5.Copy.RISCV64.Retires base s trace t) :
    ∀ e ∈ trace, ∃ off < 20, e.pc = base + BitVec.ofNat 64 off := by
  induction run with
  | done => simp
  | next site member pc fetched decoded retired preserved rest ih =>
    intro e inside
    simp only [List.mem_cons] at inside
    rcases inside with rfl | inside
    · refine ⟨site.offset, ?_, rfl⟩
      simp only [Discv5.Copy.RISCV64.sites, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · exact ih e inside


private theorem find_code {base stop : Address} {s t : Machine}
    {trace : List Discv5.CandidateFind.RISCV64.Event}
    (run : Discv5.CandidateFind.RISCV64.Replay base stop s trace t) :
    ∀ e ∈ trace, (∃ off < 112, (findAccess e).pc = base + BitVec.ofNat 64 off) ∨
      (∃ off < 36, (findAccess e).pc = Discv5.CandidateFind.RISCV64.target base + BitVec.ofNat 64 off) := by
  induction run with
  | done => simp
  | next site member pc inside fetched decoded retired rest ih =>
    intro e included
    simp only [List.mem_cons] at included
    rcases included with rfl | included
    · left
      refine ⟨site.offset, ?_, rfl⟩
      have h := (Discv5.CandidateFind.RISCV64.geometry member).2.2
      omega
    · exact ih e included
  | compare pc inside call resumed rest ih =>
    intro e included
    simp only [List.mem_append, List.mem_map] at included
    rcases included with ⟨child, childIn, rfl⟩ | included
    · right
      have run := call.1
      simp only [Discv5.Model.ByteEqual.RISCV64.pc, pc, Option.getD_some] at run
      obtain ⟨off, bound, location⟩ := equal_code run child childIn
      exact ⟨off, bound, location⟩
    · exact ih e included


private theorem code_offset {p : Discv5.Bucket.RISCV64.Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (callee : Callee) {a : Address}
    (off : Nat) (within : off < (childCode base callee).size)
    (address : a = childPC base callee + BitVec.ofNat 64 off) : InputCode base a := by
  subst a
  exact ⟨childCode base callee, child_code_listed base callee,
    offset_in_region (entry.textValid _ (child_code_listed base callee)) within⟩

private theorem child_code {p : Discv5.Bucket.RISCV64.Placement} {s before after : Machine} {base : Address}
    {trace : List Access} (entry : Entry p s base) (callee : Callee)
    (pc : before.regs.get? .PC = some (childPC base callee))
    (run : ChildRun base callee before trace after) : ∀ e ∈ trace, InputCode base e.pc := by
  cases run with
  | equal done =>
    intro e included
    obtain ⟨source, sourceIn, rfl⟩ := List.mem_map.mp included
    have walked := done.1
    simp only [Discv5.Model.ByteEqual.RISCV64.pc, pc, Option.getD_some] at walked
    obtain ⟨off, bound, address⟩ := equal_code walked source sourceIn
    exact code_offset entry .equal off bound address
  | closer done =>
    intro e included
    obtain ⟨source, sourceIn, rfl⟩ := List.mem_map.mp included
    have walked := done.1
    simp only [Discv5.Model.Closer.RISCV64.pc, pc, Option.getD_some] at walked
    obtain ⟨off, bound, address⟩ := closer_code walked source sourceIn
    exact code_offset entry .closer off bound address
  | copy done =>
    intro e included
    obtain ⟨source, sourceIn, rfl⟩ := List.mem_map.mp included
    obtain ⟨off, bound, address⟩ := copy_code done.retires source sourceIn
    exact code_offset entry .copy off bound address
  | find done =>
    intro e included
    obtain ⟨source, sourceIn, rfl⟩ := List.mem_map.mp included
    rcases find_code done.1 source sourceIn with ⟨off, bound, address⟩ | ⟨off, bound, address⟩
    · exact code_offset entry .find off bound address
    · have target : Discv5.CandidateFind.RISCV64.target (childPC base .find) = childPC base .equal := by
        simp [Discv5.CandidateFind.RISCV64.target, childPC, Callee.targetDelta,
          BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rw [target] at address
      exact code_offset entry .equal off bound address

theorem replay_code {p : Discv5.Bucket.RISCV64.Placement} {s before after : Machine} {base : Address}
    {trace : List Access} (entry : Entry p s base) (run : Replay base (link s) before trace after) :
    ∀ e ∈ trace, InputCode base e.pc := by
  induction run with
  | done => simp
  | next i pc inside fetched decoded retired rest ih =>
    intro e included
    simp only [List.mem_cons] at included
    rcases included with rfl | included
    · refine ⟨code base, code_listed base, ?_⟩
      apply offset_in_region (entry.textValid _ (code_listed base))
      have fit := (site_fits i).2.1
      have small : image.length ≤ executableExtent := by decide +kernel
      change (siteAt i).offset < executableExtent
      have width : 0 < (siteAt i).encoding.width := by cases (siteAt i).encoding <;> simp [Discv5.LogDistance.RISCV64.Encoding.width]
      omega
    · exact ih e included
  | child callee offset linked pc inside caller call returned rest ih =>
    intro e included
    rcases List.mem_append.mp included with first | later
    · exact child_code entry callee pc call e first
    · exact ih e later


theorem replay_pc_granted {p : Discv5.Bucket.RISCV64.Placement} {s before after : Machine} {base : Address}
    {trace : List Access} (entry : Entry p s base) (run : Replay base (link s) before trace after) :
    ∀ e ∈ trace, p.executable e.pc ∧ p.ordinary (p.physical e.pc) := by
  intro e included
  exact entry.platform.execGrant e.pc (replay_code entry run e included)


theorem caller_fetch_granted {p : Discv5.Bucket.RISCV64.Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (site : SiteIndex) (g : Address × Nat)
    (seen : g ∈ Discv5.LogDistance.RISCV64.granulesAt (sitePC base site) (siteAt site).encoding)
    (i : Nat) (fit : i < g.2) :
    InputCode base (g.1 + BitVec.ofNat 64 i) ∧ p.executable (g.1 + BitVec.ofNat 64 i) := by
  let pc := sitePC base site
  obtain ⟨_, bound, geometry⟩ := site_fits site
  have validRegion := entry.textValid _ (code_listed base)
  have valid : base.toNat + 236 ≤ 2^64 := validRegion
  have widthTwo : 2 ≤ (siteAt site).encoding.width := by
    cases (siteAt site).encoding <;> simp [Discv5.LogDistance.RISCV64.Encoding.width]
  change (siteAt site).offset + (siteAt site).encoding.width ≤ 234 at bound
  change ((siteAt site).offset % 4 = 0 ∨ (siteAt site).encoding.width = 4 → (siteAt site).offset + 4 ≤ 236) at geometry
  have imageSmall : image.length ≤ 236 := by decide +kernel
  have pcNat : pc.toNat = base.toNat + (siteAt site).offset := by
    simp only [pc, sitePC, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show (siteAt site).offset < 2^64 by omega),
      Nat.mod_eq_of_lt (show base.toNat + (siteAt site).offset < 2^64 by omega)]
  change g ∈ Discv5.LogDistance.RISCV64.granulesAt pc (siteAt site).encoding at seen
  have owned : (code base).Contains (g.1 + BitVec.ofNat 64 i) := by
    unfold Discv5.LogDistance.RISCV64.granulesAt at seen
    split at seen
    · rename_i aligned
      have offAlign : (siteAt site).offset % 4 = 0 := by
        have baseAlign := entry.alignment
        rw [word_aligned_of_toNat, pcNat] at aligned
        have pcAlign := of_decide_eq_true aligned
        omega
      rw [List.mem_singleton] at seen
      subst g
      exact Discv5.CandidateFind.RISCV64.address_span (r := code base) (off := (siteAt site).offset) validRegion (geometry (.inl offAlign)) i fit
    · cases same : (siteAt site).encoding <;> rw [same] at seen
      · rw [List.mem_singleton] at seen
        subst g
        exact Discv5.CandidateFind.RISCV64.address_span (r := code base) (off := (siteAt site).offset) validRegion (by change (siteAt site).offset + 2 ≤ 236; omega) i fit
      · have width : (siteAt site).encoding.width = 4 := by rw [same]; rfl
        have padded := geometry (.inr width)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
        rcases seen with rfl | rfl
        · exact Discv5.CandidateFind.RISCV64.address_span (r := code base) (off := (siteAt site).offset) validRegion (by change (siteAt site).offset + 2 ≤ 236; omega) i fit
        · rw [BitVec.add_assoc, show 2#64 = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]
          exact Discv5.CandidateFind.RISCV64.address_span (r := code base) (off := (siteAt site).offset) validRegion padded (2 + i) (by change i < 2 at fit; omega)
  have text : InputCode base (g.1 + BitVec.ofNat 64 i) := ⟨code base, code_listed base, owned⟩
  exact ⟨text, (entry.platform.execGrant _ text).1⟩


theorem fetch_granted_in_region {r : Region} (valid : r.Valid) (aligned : r.base.toNat % 4 = 0)
    (off : Nat) (encoding : Discv5.LogDistance.RISCV64.Encoding)
    (bound : off + encoding.width ≤ r.size)
    (geometry : off % 4 = 0 ∨ encoding.width = 4 → off + 4 ≤ r.size)
    (g : Address × Nat) (seen : g ∈ Discv5.LogDistance.RISCV64.granulesAt
      (r.base + BitVec.ofNat 64 off) encoding) (i : Nat) (fit : i < g.2) :
    r.Contains (g.1 + BitVec.ofNat 64 i) := by
  let pc := r.base + BitVec.ofNat 64 off
  have sizeValid := valid
  unfold Region.Valid at sizeValid
  have widthTwo : 2 ≤ encoding.width := by
    cases encoding <;> simp [Discv5.LogDistance.RISCV64.Encoding.width]
  have pcNat : pc.toNat = r.base.toNat + off := by
    simp only [pc, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show off < 2^64 by omega),
      Nat.mod_eq_of_lt (show r.base.toNat + off < 2^64 by omega)]
  change g ∈ Discv5.LogDistance.RISCV64.granulesAt pc encoding at seen
  unfold Discv5.LogDistance.RISCV64.granulesAt at seen
  split at seen
  · rename_i pcAligned
    have offAlign : off % 4 = 0 := by
      rw [word_aligned_of_toNat, pcNat] at pcAligned
      have bit := of_decide_eq_true pcAligned
      omega
    rw [List.mem_singleton] at seen
    subst g
    exact Discv5.CandidateFind.RISCV64.address_span (r := r) (off := off) valid (geometry (.inl offAlign)) i fit
  · cases same : encoding <;> rw [same] at seen
    · rw [List.mem_singleton] at seen
      subst g
      exact Discv5.CandidateFind.RISCV64.address_span (r := r) (off := off) valid (by omega) i fit
    · have width : encoding.width = 4 := by rw [same]; rfl
      have padded := geometry (.inr width)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
      rcases seen with rfl | rfl
      · exact Discv5.CandidateFind.RISCV64.address_span (r := r) (off := off) valid (by omega) i fit
      · rw [BitVec.add_assoc, show 2#64 = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]
        exact Discv5.CandidateFind.RISCV64.address_span (r := r) (off := off) valid padded (2 + i) (by change i < 2 at fit; omega)


private def fetchEncoding : Discv5.LoadBE.RISCV64.Encoding → Discv5.LogDistance.RISCV64.Encoding
  | .compressed w => .compressed w
  | .base w => .base w

private theorem fetchEncoding_width (e : Discv5.LoadBE.RISCV64.Encoding) :
    (fetchEncoding e).width = e.width := by cases e <;> rfl

private theorem fetchEncoding_granules (pc : Address) (e : Discv5.LoadBE.RISCV64.Encoding) :
    Discv5.LogDistance.RISCV64.granulesAt pc (fetchEncoding e) =
      Discv5.LoadBE.RISCV64.granulesAt pc e := by
  cases e <;> rfl

private theorem child_fetch_granted {p : Discv5.Bucket.RISCV64.Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (callee : Callee) (off : Nat) (encoding : Discv5.LogDistance.RISCV64.Encoding)
    (bound : off + encoding.width ≤ (childCode base callee).size)
    (geometry : off % 4 = 0 ∨ encoding.width = 4 → off + 4 ≤ (childCode base callee).size)
    (g : Address × Nat) (seen : g ∈ Discv5.LogDistance.RISCV64.granulesAt (childPC base callee + BitVec.ofNat 64 off) encoding)
    (i : Nat) (fit : i < g.2) :
    InputCode base (g.1 + BitVec.ofNat 64 i) ∧ p.executable (g.1 + BitVec.ofNat 64 i) := by
  have valid := entry.textValid _ (child_code_listed base callee)
  have alignment := child_aligned entry callee
  have inside := fetch_granted_in_region valid alignment off encoding bound geometry g seen i fit
  have text : InputCode base (g.1 + BitVec.ofNat 64 i) := ⟨childCode base callee, child_code_listed base callee, inside⟩
  exact ⟨text, (entry.platform.execGrant _ text).1⟩


private theorem equal_fetch {p : Discv5.Bucket.RISCV64.Placement} {s before after : Machine} {base : Address}
    {trace : List Discv5.Model.ByteEqual.RISCV64.Observation} (entry : Entry p s base)
    (run : Discv5.Model.ByteEqual.RISCV64.Replay (childPC base .equal) before trace after) :
    ∀ e ∈ trace, ∀ g ∈ e.fetches, ∀ i < g.2,
      InputCode base (g.1 + BitVec.ofNat 64 i) ∧ p.executable (g.1 + BitVec.ofNat 64 i) := by
  induction run with
  | done => simp
  | next site member pc fetched decoded retired rest ih =>
    intro e included g seen i fit
    simp only [List.mem_cons] at included
    rcases included with rfl | included
    · have h := (Discv5.Model.ByteEqual.RISCV64.site_bounds member).1
      change site.offset + 4 ≤ 36 at h
      have w : site.encoding.width ≤ 4 := by cases site.encoding <;> simp [Discv5.LoadBE.RISCV64.Encoding.width]
      apply child_fetch_granted entry .equal site.offset (fetchEncoding site.encoding) (by simp only [fetchEncoding_width]; change site.offset + site.encoding.width ≤ 36; omega) (by intro _; exact h) g ?_ i fit
      change g ∈ Discv5.Model.ByteEqual.RISCV64.granulesAt (childPC base .equal + BitVec.ofNat 64 site.offset) site.encoding at seen
      rw [fetchEncoding_granules]
      simpa [Discv5.Model.ByteEqual.RISCV64.granulesAt, Discv5.LoadBE.RISCV64.granulesAt] using seen
    · exact ih e included g seen i fit


private theorem closer_fetch {p : Discv5.Bucket.RISCV64.Placement} {s before after : Machine} {base : Address}
    {trace : List Discv5.Model.Closer.RISCV64.Observation} (entry : Entry p s base)
    (run : Discv5.Model.Closer.RISCV64.Replay (childPC base .closer) before trace after) :
    ∀ e ∈ trace, ∀ g ∈ e.fetches, ∀ i < g.2,
      InputCode base (g.1 + BitVec.ofNat 64 i) ∧ p.executable (g.1 + BitVec.ofNat 64 i) := by
  induction run with
  | done => simp
  | next site member pc fetched decoded retired rest ih =>
    intro e included g seen i fit
    simp only [List.mem_cons] at included
    rcases included with rfl | included
    · have h := (Discv5.Model.Closer.RISCV64.site_bounds member).1
      change site.offset + 4 ≤ 60 at h
      have w : site.encoding.width ≤ 4 := by cases site.encoding <;> simp [Discv5.LoadBE.RISCV64.Encoding.width]
      apply child_fetch_granted entry .closer site.offset (fetchEncoding site.encoding) (by simp only [fetchEncoding_width]; change site.offset + site.encoding.width ≤ 60; omega) (by intro _; exact h) g ?_ i fit
      change g ∈ Discv5.Model.Closer.RISCV64.granulesAt (childPC base .closer + BitVec.ofNat 64 site.offset) site.encoding at seen
      rw [fetchEncoding_granules]
      simpa [Discv5.Model.Closer.RISCV64.granulesAt, Discv5.LoadBE.RISCV64.granulesAt] using seen
    · exact ih e included g seen i fit


private theorem copy_fetch {p : Discv5.Bucket.RISCV64.Placement} {s before after : Machine} {base : Address}
    {trace : List Discv5.Copy.RISCV64.Access} (entry : Entry p s base)
    (run : Discv5.Copy.RISCV64.Retires (childPC base .copy) before trace after) :
    ∀ e ∈ trace, ∀ g ∈ e.granules, ∀ i < g.2,
      InputCode base (g.1 + BitVec.ofNat 64 i) ∧ p.executable (g.1 + BitVec.ofNat 64 i) := by
  induction run with
  | done => simp
  | next site member pc fetched decoded retired preserved rest ih =>
    intro e included g seen i fit
    simp only [List.mem_cons] at included
    rcases included with rfl | included
    · have bounds : site.offset + site.encoding.width ≤ 20 ∧
          (site.offset % 4 = 0 ∨ site.encoding.width = 4 → site.offset + 4 ≤ 20) := by
        simp only [Discv5.Copy.RISCV64.sites, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
      apply child_fetch_granted entry .copy site.offset (fetchEncoding site.encoding) (by simp only [fetchEncoding_width]; exact bounds.1) (by simpa only [fetchEncoding_width] using bounds.2) g ?_ i fit
      change g ∈ Discv5.LoadBE.RISCV64.granulesAt (childPC base .copy + BitVec.ofNat 64 site.offset) site.encoding at seen
      rw [fetchEncoding_granules]
      exact seen
    · exact ih e included g seen i fit


private theorem find_fetch {p : Discv5.Bucket.RISCV64.Placement} {s before after : Machine} {base stop : Address}
    {trace : List Discv5.CandidateFind.RISCV64.Event} (entry : Entry p s base)
    (run : Discv5.CandidateFind.RISCV64.Replay (childPC base .find) stop before trace after) :
    ∀ e ∈ trace, ∀ g ∈ (findAccess e).fetches, ∀ i < g.2,
      InputCode base (g.1 + BitVec.ofNat 64 i) ∧ p.executable (g.1 + BitVec.ofNat 64 i) := by
  induction run with
  | done => simp
  | next site member pc inside fetched decoded retired rest ih =>
    intro e included g seen i fit
    simp only [List.mem_cons] at included
    rcases included with rfl | included
    · have h := (Discv5.CandidateFind.RISCV64.geometry member).2.2
      change site.offset + 4 ≤ 112 at h
      have w : site.encoding.width ≤ 4 := by cases site.encoding <;> simp [Discv5.LogDistance.RISCV64.Encoding.width]
      apply child_fetch_granted entry .find site.offset site.encoding (by change site.offset + site.encoding.width ≤ 112; omega) (by intro _; exact h) g ?_ i fit
      exact seen
    · exact ih e included g seen i fit
  | compare pc inside call resumed rest ih =>
    intro e included g seen i fit
    simp only [List.mem_append, List.mem_map] at included
    rcases included with ⟨child, childIn, rfl⟩ | included
    · have walked := call.1
      simp only [Discv5.Model.ByteEqual.RISCV64.pc, pc, Option.getD_some] at walked
      have target : Discv5.CandidateFind.RISCV64.target (childPC base .find) = childPC base .equal := by
        simp [Discv5.CandidateFind.RISCV64.target, childPC, Callee.targetDelta,
          BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rw [target] at walked
      exact equal_fetch entry walked child childIn g seen i fit
    · exact ih e included g seen i fit


private theorem child_fetch {p : Discv5.Bucket.RISCV64.Placement} {s before after : Machine} {base : Address}
    {trace : List Access} (entry : Entry p s base) (callee : Callee)
    (pc : before.regs.get? .PC = some (childPC base callee))
    (run : ChildRun base callee before trace after) :
    ∀ e ∈ trace, ∀ g ∈ e.fetches, ∀ i < g.2,
      InputCode base (g.1 + BitVec.ofNat 64 i) ∧ p.executable (g.1 + BitVec.ofNat 64 i) := by
  cases run with
  | equal done =>
    intro e included g seen i fit
    obtain ⟨source, sourceIn, rfl⟩ := List.mem_map.mp included
    have walked := done.1
    simp only [Discv5.Model.ByteEqual.RISCV64.pc, pc, Option.getD_some] at walked
    exact equal_fetch entry walked source sourceIn g seen i fit
  | closer done =>
    intro e included g seen i fit
    obtain ⟨source, sourceIn, rfl⟩ := List.mem_map.mp included
    have walked := done.1
    simp only [Discv5.Model.Closer.RISCV64.pc, pc, Option.getD_some] at walked
    exact closer_fetch entry walked source sourceIn g seen i fit
  | copy done =>
    intro e included g seen i fit
    obtain ⟨source, sourceIn, rfl⟩ := List.mem_map.mp included
    exact copy_fetch entry done.retires source sourceIn g seen i fit
  | find done =>
    intro e included g seen i fit
    obtain ⟨source, sourceIn, rfl⟩ := List.mem_map.mp included
    exact find_fetch entry done.1 source sourceIn g seen i fit

theorem replay_fetch_granted {p : Discv5.Bucket.RISCV64.Placement} {s before after : Machine} {base : Address}
    {trace : List Access} (entry : Entry p s base) (run : Replay base (link s) before trace after) :
    ∀ e ∈ trace, ∀ g ∈ e.fetches, ∀ i < g.2,
      InputCode base (g.1 + BitVec.ofNat 64 i) ∧ p.executable (g.1 + BitVec.ofNat 64 i) := by
  induction run with
  | done => simp
  | next site pc inside fetched decoded retired rest ih =>
    intro e included g seen i fit
    simp only [List.mem_cons] at included
    rcases included with rfl | included
    · exact caller_fetch_granted entry site g seen i fit
    · exact ih e included g seen i fit
  | child callee offset linked pc inside caller call returned rest ih =>
    intro e included g seen i fit
    rcases List.mem_append.mp included with first | later
    · exact child_fetch entry callee pc call e first g seen i fit
    · exact ih e later g seen i fit


theorem replay_fetch_ordinary {p : Discv5.Bucket.RISCV64.Placement} {s before after : Machine} {base : Address}
    {trace : List Access} (entry : Entry p s base) (run : Replay base (link s) before trace after) :
    ∀ e ∈ trace, ∀ g ∈ e.fetches, ∀ i < g.2,
      p.ordinary (p.physical (g.1 + BitVec.ofNat 64 i)) := by
  intro e included g seen i fit
  exact (entry.platform.execGrant _ (replay_fetch_granted entry run e included g seen i fit).1).2

end Discv5.CandidateInsert.RISCV64
