import Proofs.Discv5EntrySetRISCV64TraceUnique

namespace Discv5.EntrySet.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine link granulesAt)
open Discv5.Bucket.RISCV64 (Placement)
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private theorem address_span {r : Region} {off width : Nat} (valid : r.Valid)
    (bound : off + width ≤ r.size) (i : Nat) (fit : i < width) :
    r.Contains (r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact offset_in_region valid (by omega)

theorem fetch_granted_in_region {r : Region} (valid : r.Valid)
    (off : Nat) (encoding : Discv5.LogDistance.RISCV64.Encoding)
    (bound : off + encoding.width ≤ r.size)
    (geometry : is_aligned_vaddr (.Virtaddr (r.base + BitVec.ofNat 64 off)) 4 = true → off + 4 ≤ r.size)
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
    rw [List.mem_singleton] at seen
    subst g
    exact address_span (r := r) (off := off) valid (geometry pcAligned) i fit
  · cases same : encoding <;> rw [same] at seen
    · rw [List.mem_singleton] at seen
      subst g
      exact address_span (r := r) (off := off) valid (by omega) i fit
    · have width : encoding.width = 4 := by rw [same]; rfl
      have padded : off + 4 ≤ r.size := by omega
      simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
      rcases seen with rfl | rfl
      · exact address_span (r := r) (off := off) valid (by omega) i fit
      · rw [BitVec.add_assoc, show 2#64 = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]
        exact address_span (r := r) (off := off) valid padded (2 + i) (by change i < 2 at fit; omega)


private def fetchEncoding : Discv5.LoadBE.RISCV64.Encoding → Discv5.LogDistance.RISCV64.Encoding
  | .compressed w => .compressed w
  | .base w => .base w

private theorem fetchEncoding_width (e : Discv5.LoadBE.RISCV64.Encoding) :
    (fetchEncoding e).width = e.width := by cases e <;> rfl

private theorem fetchEncoding_granules (pc : Address) (e : Discv5.LoadBE.RISCV64.Encoding) :
    Discv5.LogDistance.RISCV64.granulesAt pc (fetchEncoding e) =
      Discv5.LoadBE.RISCV64.granulesAt pc e := by
  cases e <;> rfl

theorem caller_fetch_granted {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (site : SiteIndex) (g : Address × Nat)
    (seen : g ∈ granulesAt (sitePC base site) (siteAt site).encoding)
    (i : Nat) (fit : i < g.2) : Text base (g.1 + BitVec.ofNat 64 i) := by
  have geom := geometry (listed site)
  have width : (siteAt site).encoding.width ≤ 4 := by cases (siteAt site).encoding <;> simp [Discv5.LogDistance.RISCV64.Encoding.width]
  have inside := fetch_granted_in_region (entry.textValid (callerCode base) (by simp [text]))
    (siteAt site).offset (siteAt site).encoding (by change (siteAt site).offset + _ ≤ 256; omega)
    (by intro _; change (siteAt site).offset + 4 ≤ 256; omega) g seen i fit
  exact ⟨callerCode base,by simp [text],inside⟩

private theorem copy_fetch_granted {p : Placement} {s before after : Machine} {base : Address}
    {trace : List Discv5.Copy.RISCV64.Access} (entry : Entry p s base)
    (run : Discv5.Copy.RISCV64.Retires (copyPC base) before trace after) :
    ∀ e ∈ trace, ∀ g ∈ e.granules, ∀ i < g.2, Text base (g.1 + BitVec.ofNat 64 i) := by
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
      have width : site.encoding.width ≤ 4 := by cases site.encoding <;> simp [Discv5.LoadBE.RISCV64.Encoding.width]
      have inside := fetch_granted_in_region (entry.textValid (copyCode base) (by simp [text]))
        site.offset (fetchEncoding site.encoding) (by simp only [fetchEncoding_width]; change site.offset + site.encoding.width ≤ 20; omega)
        (by
          intro aligned
          apply bounds.2
          left
          have valid := entry.textValid (copyCode base) (by simp [text])
          change (copyPC base).toNat + 20 ≤ 2^64 at valid
          have small : site.offset < 2^64 := by omega
          have pcNat : (copyPC base + BitVec.ofNat 64 site.offset).toNat = (copyPC base).toNat + site.offset := by
            simp [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,
              Nat.mod_eq_of_lt (show (copyPC base).toNat + site.offset < 2^64 by omega)]
          change is_aligned_vaddr (.Virtaddr (copyPC base + BitVec.ofNat 64 site.offset)) 4 = true at aligned

          rw [word_aligned_of_toNat, pcNat] at aligned
          have alignBase := entry.copyAlignment
          have yes := of_decide_eq_true aligned
          omega) g (by rw [fetchEncoding_granules]; exact seen) i fit
      exact ⟨copyCode base,by simp [text],inside⟩
    · exact ih e included g seen i fit

theorem replay_fetch_granted {p : Placement} {s before after : Machine} {base : Address}
    {trace : List Access} (entry : Entry p s base) (run : Replay base (link s) before trace after) :
    ∀ e ∈ trace, ∀ g ∈ e.fetches, ∀ i < g.2,
      Text base (g.1 + BitVec.ofNat 64 i) ∧ p.executable (g.1 + BitVec.ofNat 64 i) ∧
      p.ordinary (p.physical (g.1 + BitVec.ofNat 64 i)) := by
  induction run with
  | done => simp
  | next site pc inside fetched decoded retired rest ih =>
    intro e included g seen i fit
    simp only [List.mem_cons] at included
    rcases included with rfl | included
    · have text := caller_fetch_granted entry site g seen i fit
      exact ⟨text,entry.platform.execGrant _ text⟩
    · exact ih e included g seen i fit
  | copy offset linked pc inside caller call returned rest ih =>
    intro e included g seen i fit
    rcases List.mem_append.mp included with first | later
    · obtain ⟨source,sourceIn,rfl⟩ := List.mem_map.mp first
      have text := copy_fetch_granted entry call.retires source sourceIn g seen i fit
      exact ⟨text,entry.platform.execGrant _ text⟩
    · exact ih e later g seen i fit

end Discv5.EntrySet.RISCV64
