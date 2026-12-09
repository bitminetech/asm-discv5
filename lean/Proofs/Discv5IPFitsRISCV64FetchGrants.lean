import Models.Discv5IPFitsRISCV64Claims
import Proofs.Discv5IPFitsRISCV64FullDeterminism

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
namespace Discv5.IPFits.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site granulesAt)
open Discv5.Bucket.RISCV64 (Placement Access observe)

theorem caller_fetch_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {site : Site} (member : site ∈ sites) (fetch : Address × Nat)
    (fromSite : fetch ∈ granulesAt (base + BitVec.ofNat 64 site.offset) site.encoding) (i : Nat) (fit : i < fetch.2) :
    let addr := fetch.1 + BitVec.ofNat 64 i
    (callerCode base).Contains addr ∧ p.executable addr := by
  dsimp only
  have bounds := (geometry member).2.2
  let pc := base + BitVec.ofNat 64 site.offset
  have ordinary : ∀ j < 4, (callerCode base).Contains (pc + BitVec.ofNat 64 j) := body_span entry.callerValid bounds
  have owns : (callerCode base).Contains (fetch.1 + BitVec.ofNat 64 i) := by
    change fetch ∈ granulesAt pc site.encoding at fromSite
    unfold granulesAt at fromSite
    split at fromSite
    · simp only [List.mem_singleton] at fromSite
      subst fetch
      exact ordinary i fit
    · cases h : site.encoding <;> rw [h] at fromSite
      · simp only [List.mem_singleton] at fromSite
        subst fetch
        exact ordinary i (by change i < 2 at fit; omega)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at fromSite
        rcases fromSite with rfl | rfl
        · exact ordinary i (by change i < 2 at fit; omega)
        · rw [BitVec.add_assoc, show 2#64 = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]
          exact ordinary (2 + i) (by change i < 2 at fit; omega)
  exact ⟨owns, entry.platform.execGrant _ (.inl owns)⟩

def CallerFetchGranted (p : Placement) (base : Address) : Event → Prop
  | .caller access => ∀ fetch ∈ access.granules, ∀ i < fetch.2,
      (callerCode base).Contains (fetch.1 + BitVec.ofNat 64 i) ∧ p.executable (fetch.1 + BitVec.ofNat 64 i)
  | .lan _ | .prefix _ => True

theorem replay_caller_fetch_granted {p : Placement} {initial s t : Machine} {base stop : Address} {trace : List Event}
    (entry : Entry p initial base) (run : Replay base stop s trace t) :
    ∀ event ∈ trace, CallerFetchGranted p base event := by
  induction run with
  | done => simp
  | next site member pc inside fetched decoded retired rest ih =>
    intro event inTrace
    simp only [List.mem_cons] at inTrace
    rcases inTrace with rfl | inTail
    · change ∀ fetch ∈ granulesAt (base + BitVec.ofNat 64 site.offset) site.encoding, ∀ i < fetch.2, _
      intro fetch belongs i fit
      exact caller_fetch_granted entry member fetch belongs i fit
    · exact ih event inTail
  | lan pc inside call resume rest ih =>
    intro event inTrace
    simp only [List.mem_append, List.mem_map] at inTrace
    rcases inTrace with ⟨obs, _, rfl⟩ | inTail
    · trivial
    · exact ih event inTail
  | prefixCall pc inside call resume rest ih =>
    intro event inTrace
    simp only [List.mem_append, List.mem_map] at inTrace
    rcases inTrace with ⟨obs, _, rfl⟩ | inTail
    · trivial
    · exact ih event inTail

end Discv5.IPFits.RISCV64

namespace Discv5.IPFits.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)

theorem lan_fetch_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {site : Discv5.LoadBE.RISCV64.Site} (member : site ∈ Discv5.IPLAN.RISCV64.sites)
    (fetch : Address × Nat)
    (seen : fetch ∈ Discv5.LoadBE.RISCV64.granulesAt (lanTarget base + BitVec.ofNat 64 site.offset) site.encoding)
    (i : Nat) (fit : i < fetch.2) :
    (lanCode base).Contains (fetch.1 + BitVec.ofNat 64 i) ∧ p.executable (fetch.1 + BitVec.ofNat 64 i) := by
  obtain ⟨slot, rfl⟩ := Discv5.IPLAN.RISCV64.site_for member
  have span := covered_granules entry.lanValid (lan_alignment entry) (Discv5.IPLAN.RISCV64.site_geometry slot) seen
  exact ⟨span i fit, entry.platform.execGrant _ (.inr (.inl (span i fit)))⟩

theorem prefix_fetch_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {site : Discv5.LoadBE.RISCV64.Site} (member : site ∈ Discv5.Model.PrefixEqual.RISCV64.sites)
    (fetch : Address × Nat)
    (seen : fetch ∈ Discv5.LoadBE.RISCV64.granulesAt (prefixTarget base + BitVec.ofNat 64 site.offset) site.encoding)
    (i : Nat) (fit : i < fetch.2) :
    (prefixCode base).Contains (fetch.1 + BitVec.ofNat 64 i) ∧ p.executable (fetch.1 + BitVec.ofNat 64 i) := by
  have low : site.offset + 2 ≤ 60 := (Discv5.Model.PrefixEqual.RISCV64.site_bounds member).2
  let pc := prefixTarget base + BitVec.ofNat 64 site.offset
  have owns : (prefixCode base).Contains (fetch.1 + BitVec.ofNat 64 i) := by
    change fetch ∈ Discv5.LoadBE.RISCV64.granulesAt pc site.encoding at seen
    unfold Discv5.LoadBE.RISCV64.granulesAt at seen
    by_cases aligned : LeanRV64D.Functions.is_aligned_vaddr (.Virtaddr pc) 4 = true
    · rw [if_pos aligned] at seen
      obtain rfl := List.mem_singleton.mp seen
      have span := region_span entry.prefixValid (Discv5.Model.PrefixEqual.RISCV64.site_word_bound (prefix_alignment entry) member aligned)
      exact span i fit
    · rw [if_neg aligned] at seen
      cases form : site.encoding with
      | compressed half =>
        rw [form] at seen
        obtain rfl := List.mem_singleton.mp seen
        exact (region_span entry.prefixValid low) i fit
      | base word =>
        rw [form] at seen
        simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
        rcases seen with rfl | rfl
        · exact (region_span entry.prefixValid low) i fit
        · change (prefixCode base).Contains (prefixTarget base + BitVec.ofNat 64 site.offset + 2#64 + BitVec.ofNat 64 i)
          rw [show 2#64 = BitVec.ofNat 64 2 from rfl, address_offset]
          have full := Discv5.Model.PrefixEqual.RISCV64.site_base_bound member form
          have span := region_span entry.prefixValid (show site.offset + 2 + 2 ≤ (prefixCode base).size by change site.offset + 4 ≤ 60 at full; change site.offset + 2 + 2 ≤ 60; omega)
          simpa only [prefixCode, address_offset, Nat.add_assoc] using span i fit
  exact ⟨owns, entry.platform.execGrant _ (.inr (.inr owns))⟩

theorem lan_replay_fetch {p : Placement} {initial u v : Machine} {base stop : Address}
    {trace : List Discv5.IPLAN.RISCV64.Observation} (entry : Entry p initial base)
    (run : Discv5.IPLAN.RISCV64.Replay (lanTarget base) stop u trace v) :
    ∀ obs ∈ trace, FetchGranted p base (.lan obs) := by
  induction run with
  | done => simp
  | next site member pc inside fetched decoded retired rest ih =>
    intro obs inTrace
    simp only [List.mem_cons] at inTrace
    rcases inTrace with rfl | inTail
    · change ∀ fetch ∈ Discv5.LoadBE.RISCV64.granulesAt (lanTarget base + BitVec.ofNat 64 site.offset) site.encoding, ∀ i < fetch.2, _
      intro fetch belongs i fit
      exact lan_fetch_granted entry member fetch belongs i fit
    · exact ih obs inTail

theorem prefix_replay_fetch {p : Placement} {initial u v : Machine} {base : Address}
    {trace : List Discv5.Model.PrefixEqual.RISCV64.Observation} (entry : Entry p initial base)
    (run : Discv5.Model.PrefixEqual.RISCV64.Replay (prefixTarget base) u trace v) :
    ∀ obs ∈ trace, FetchGranted p base (.prefix obs) := by
  induction run with
  | done => simp
  | next site member pc fetched decoded retired rest ih =>
    intro obs inTrace
    simp only [List.mem_cons] at inTrace
    rcases inTrace with rfl | inTail
    · change ∀ fetch ∈ Discv5.LoadBE.RISCV64.granulesAt (prefixTarget base + BitVec.ofNat 64 site.offset) site.encoding, ∀ i < fetch.2, _
      intro fetch belongs i fit
      exact prefix_fetch_granted entry member fetch belongs i fit
    · exact ih obs inTail

theorem replay_fetch_granted {p : Placement} {initial s t : Machine} {base stop : Address} {trace : List Event}
    (entry : Entry p initial base) (run : Replay base stop s trace t) :
    ∀ event ∈ trace, FetchGranted p base event := by
  induction run with
  | done => simp
  | next site member pc inside fetched decoded retired rest ih =>
    intro event inTrace
    simp only [List.mem_cons] at inTrace
    rcases inTrace with rfl | inTail
    · change ∀ fetch ∈ Discv5.LogDistance.RISCV64.granulesAt (base + BitVec.ofNat 64 site.offset) site.encoding, ∀ i < fetch.2, _
      intro fetch belongs i fit
      exact caller_fetch_granted entry member fetch belongs i fit
    · exact ih event inTail
  | @lan child middle final childTrace tail atPC inside call resume rest ih =>
    have childPC : Discv5.IPLAN.RISCV64.pc child = lanTarget base := by
      unfold Discv5.IPLAN.RISCV64.pc
      rw [atPC]
      rfl
    have childRun := call.1
    rw [childPC] at childRun
    intro event inTrace
    simp only [List.mem_append, List.mem_map] at inTrace
    rcases inTrace with ⟨obs, belongs, rfl⟩ | inTail
    · exact lan_replay_fetch entry childRun obs belongs
    · exact ih event inTail
  | @prefixCall child middle final childTrace tail atPC inside call resume rest ih =>
    have childPC : Discv5.Model.PrefixEqual.RISCV64.pc child = prefixTarget base := by
      unfold Discv5.Model.PrefixEqual.RISCV64.pc
      rw [atPC]
      rfl
    have childRun := call.1
    rw [childPC] at childRun
    intro event inTrace
    simp only [List.mem_append, List.mem_map] at inTrace
    rcases inTrace with ⟨obs, belongs, rfl⟩ | inTail
    · exact prefix_replay_fetch entry childRun obs belongs
    · exact ih event inTail

end Discv5.IPFits.RISCV64
