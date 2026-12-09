import Models.Discv5IPFitsRISCV64Native
import Proofs.Discv5IPFitsRISCV64RestTrace

set_option maxRecDepth 100000
set_option maxHeartbeats 1800000
namespace Discv5.IPFits.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Encoding)

def convert : Discv5.LoadBE.RISCV64.Encoding → Encoding
  | .compressed w => .compressed w
  | .base w => .base w
theorem converted_fetch (e : Discv5.LoadBE.RISCV64.Encoding) : (convert e).fetchResult = e.fetchResult := by cases e <;> rfl
theorem converted_decode (e : Discv5.LoadBE.RISCV64.Encoding) : (convert e).decode = e.decode := by cases e <;> rfl
theorem converted_width (e : Discv5.LoadBE.RISCV64.Encoding) : (convert e).width = e.width := by cases e <;> rfl

theorem caller_retire {site : Discv5.LogDistance.RISCV64.Site} (member : site ∈ sites) :
    Discv5.IPFits.RISCV64.retireDecoded site.encoding.width site.instr = nativeRetireDecoded site.encoding.width site.instr := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem lan_retire {site : Discv5.LoadBE.RISCV64.Site} (member : site ∈ Discv5.IPLAN.RISCV64.sites) :
    Discv5.IPLAN.RISCV64.retireDecoded site.encoding.width site.instr = nativeRetireDecoded site.encoding.width site.instr := by
  simp only [Discv5.IPLAN.RISCV64.sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem prefix_retire {site : Discv5.LoadBE.RISCV64.Site} (member : site ∈ Discv5.Model.PrefixEqual.RISCV64.sites) :
    Discv5.Model.PrefixEqual.RISCV64.retireDecoded site.encoding.width site.instr = nativeRetireDecoded site.encoding.width site.instr := by
  simp only [Discv5.Model.PrefixEqual.RISCV64.sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem NativeRun.append {stop : Address} {s t u : Machine} {n m : Nat}
    (a : NativeRun stop s n t) (b : NativeRun stop t m u) : NativeRun stop s (n + m) u := by
  induction a with
  | done => simpa using b
  | next away step tail ih => simpa [Nat.succ_add] using NativeRun.next away step (ih b)

theorem lan_away {p : Discv5.Bucket.RISCV64.Placement} {initial : Machine} {base : Address}
    (entry : Entry p initial base) : ∀ site ∈ Discv5.IPLAN.RISCV64.sites,
      lanTarget base + BitVec.ofNat 64 site.offset ≠ returnPC initial := by
  intro site member equal
  apply entry.linkApart.1
  rw [← equal]
  obtain ⟨i, rfl⟩ := Discv5.IPLAN.RISCV64.site_for member
  have bounds := Discv5.IPLAN.RISCV64.site_offset i
  have span := address_span entry.lanValid (off := (Discv5.IPLAN.RISCV64.siteAt i).offset) (width := 1) (by change _ + 1 ≤ 172; omega)
  exact .inr (.inl (by simpa only [BitVec.add_zero] using span 0 (by decide)))

theorem prefix_away {p : Discv5.Bucket.RISCV64.Placement} {initial : Machine} {base : Address}
    (entry : Entry p initial base) : ∀ site ∈ Discv5.Model.PrefixEqual.RISCV64.sites,
      prefixTarget base + BitVec.ofNat 64 site.offset ≠ returnPC initial := by
  intro site member equal
  apply entry.linkApart.1
  rw [← equal]
  have bounds := (Discv5.Model.PrefixEqual.RISCV64.site_bounds member).2
  change site.offset + 2 ≤ 60 at bounds
  have span := address_span entry.prefixValid (off := site.offset) (width := 1) (by change _ + 1 ≤ 60; omega)
  exact .inr (.inr (by simpa only [BitVec.add_zero] using span 0 (by decide)))

private theorem lan_native {p : Discv5.Bucket.RISCV64.Placement} {initial s t : Machine} {base stop : Address}
    {trace : List Discv5.IPLAN.RISCV64.Observation} (entry : Entry p initial base)
    (run : Discv5.IPLAN.RISCV64.Replay (lanTarget base) stop s trace t) :
    NativeRun (returnPC initial) s trace.length t := by
  induction run with
  | done => exact .done _
  | next site member pc inside fetched decoded retired tail ih =>
    apply NativeRun.next ?_ (.step (convert site.encoding) site.instr ?_ ?_ ?_) ih
    · intro same
      exact lan_away entry site member (Option.some.inj (pc.symm.trans same))
    · rw [converted_fetch]; exact fetched
    · rw [converted_decode]; exact decoded
    · rw [converted_width, ← lan_retire member]; exact retired

private theorem prefix_native {p : Discv5.Bucket.RISCV64.Placement} {initial s t : Machine} {base : Address}
    {trace : List Discv5.Model.PrefixEqual.RISCV64.Observation} (entry : Entry p initial base)
    (run : Discv5.Model.PrefixEqual.RISCV64.Replay (prefixTarget base) s trace t) :
    NativeRun (returnPC initial) s trace.length t := by
  induction run with
  | done => exact .done _
  | next site member pc fetched decoded retired tail ih =>
    apply NativeRun.next ?_ (.step (convert site.encoding) site.instr ?_ ?_ ?_) ih
    · intro same
      exact prefix_away entry site member (Option.some.inj (pc.symm.trans same))
    · rw [converted_fetch]; exact fetched
    · rw [converted_decode]; exact decoded
    · rw [converted_width, ← prefix_retire member]; exact retired

theorem replay_native {p : Discv5.Bucket.RISCV64.Placement} {initial s t : Machine} {base : Address}
    {trace : List Event} (entry : Entry p initial base) (run : Replay base (returnPC initial) s trace t) :
    NativeRun (returnPC initial) s trace.length t := by
  induction run with
  | done => exact .done _
  | next site member pc inside fetched decoded retired tail ih =>
    apply NativeRun.next ?_ (.step site.encoding site.instr fetched decoded ?_) ih
    · intro same
      exact inside (Option.some.inj (pc.symm.trans same))
    · rw [← caller_retire member]; exact retired
  | @lan child middle final childTrace tail atPC inside call resume rest ih =>
    have childPC : Discv5.IPLAN.RISCV64.pc child = lanTarget base := by
      unfold Discv5.IPLAN.RISCV64.pc
      rw [atPC]
      rfl
    have childRun := call.1
    rw [childPC] at childRun
    have both := (lan_native entry childRun).append ih
    simpa only [List.length_append, List.length_map] using both
  | @prefixCall child middle final childTrace tail atPC inside call resume rest ih =>
    have childPC : Discv5.Model.PrefixEqual.RISCV64.pc child = prefixTarget base := by
      unfold Discv5.Model.PrefixEqual.RISCV64.pc
      rw [atPC]
      rfl
    have childRun := call.1
    rw [childPC] at childRun
    have both := (prefix_native entry childRun).append ih
    simpa only [List.length_append, List.length_map] using both

theorem native_bounded_progress {p : Discv5.Bucket.RISCV64.Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) :
    ∃ n t, n ≤ 95146 ∧ NativeRun (returnPC s) s n t ∧ t.regs.get? .PC = some (returnPC s) ∧
      t.regs.get? .x10 = some (result p s) ∧ Frame p s t ∧
      (∀ m u, NativeRun (returnPC s) s m u → ∃ k, NativeRun (returnPC s) u k t ∧ m + k = n) ∧
      (∀ m u, NativeRun (returnPC s) s m u → m < n → ∃ v, NativeStep u v) := by
  obtain ⟨t, trace, run, bound, frame, returned, value, sp, saved⟩ := function_run_bounded entry
  have native := replay_native entry run
  refine ⟨trace.length, t, bound, native, returned, value, frame, ?_, ?_⟩
  · intro m u steps
    exact native.extension steps returned
  · intro m u steps short
    exact native.progress steps returned short

theorem native_prefix_bound {p : Discv5.Bucket.RISCV64.Placement} {s u : Machine} {base : Address} {n : Nat}
    (entry : Entry p s base) (steps : NativeRun (returnPC s) s n u) : n ≤ 95146 := by
  obtain ⟨count, t, bound, native, returned, value, frame, extend, progress⟩ := native_bounded_progress entry
  have shorter := native.prefix_bound steps returned
  omega

theorem native_completed_exact {p : Discv5.Bucket.RISCV64.Placement} {s t : Machine} {base : Address} {n : Nat}
    (entry : Entry p s base) (run : NativeRun (returnPC s) s n t)
    (returned : t.regs.get? .PC = some (returnPC s)) :
    Frame p s t ∧ t.regs.get? .x10 = some (result p s) ∧
    t.regs.get? .x2 = s.regs.get? .x2 ∧
    (∀ i < 13, Discv5.Bucket.RISCV64.savedGpr t i = Discv5.Bucket.RISCV64.savedGpr s i) := by
  obtain ⟨final, trace, completed, bound, frame, pc, value, sp, saved⟩ := function_run_bounded entry
  have native := replay_native entry completed
  obtain ⟨same, _⟩ := run.unique_finished native returned pc
  subst final
  exact ⟨frame, value, sp, saved⟩

end Discv5.IPFits.RISCV64
