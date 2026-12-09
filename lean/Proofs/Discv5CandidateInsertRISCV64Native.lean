import Models.Discv5CandidateInsertRISCV64Native
import Proofs.Discv5CandidateInsertRISCV64Function

namespace Discv5.CandidateInsert.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Encoding link)

private def convert : Discv5.LoadBE.RISCV64.Encoding → Encoding
  | .compressed w => .compressed w
  | .base w => .base w

private theorem converted_fetch (e : Discv5.LoadBE.RISCV64.Encoding) :
    (convert e).fetchResult = e.fetchResult := by cases e <;> rfl
private theorem converted_decode (e : Discv5.LoadBE.RISCV64.Encoding) :
    (convert e).decode = e.decode := by cases e <;> rfl
private theorem converted_width (e : Discv5.LoadBE.RISCV64.Encoding) :
    (convert e).width = e.width := by cases e <;> rfl

private theorem equal_retire {site : Discv5.LoadBE.RISCV64.Site}
    (member : site ∈ Discv5.Model.ByteEqual.RISCV64.sites) :
    Discv5.Model.ByteEqual.RISCV64.retireDecoded site.encoding.width site.instr =
      nativeRetireDecoded site.encoding.width site.instr := by
  simp only [Discv5.Model.ByteEqual.RISCV64.sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem closer_retire {site : Discv5.LoadBE.RISCV64.Site}
    (member : site ∈ Discv5.Model.Closer.RISCV64.sites) :
    Discv5.Model.Closer.RISCV64.retireDecoded site.encoding.width site.instr =
      nativeRetireDecoded site.encoding.width site.instr := by
  simp only [Discv5.Model.Closer.RISCV64.sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem copy_retire {site : Discv5.LoadBE.RISCV64.Site}
    (member : site ∈ Discv5.Copy.RISCV64.sites) :
    Discv5.Copy.RISCV64.retireDecoded site.encoding.width site.instr =
      nativeRetireDecoded site.encoding.width site.instr := by
  simp only [Discv5.Copy.RISCV64.sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem caller_retire {site : Discv5.LogDistance.RISCV64.Site}
    (member : site ∈ sites) :
    retireDecoded site.encoding.width site.instr = nativeRetireDecoded site.encoding.width site.instr := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem find_retire {site : Discv5.LogDistance.RISCV64.Site}
    (member : site ∈ Discv5.CandidateFind.RISCV64.sites) :
    Discv5.CandidateFind.RISCV64.retireDecoded site.encoding.width site.instr =
      nativeRetireDecoded site.encoding.width site.instr := by
  simp only [Discv5.CandidateFind.RISCV64.sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem NativeRun.append {stop : Address} {s t u : Machine} {n m : Nat}
    (a : NativeRun stop s n t) (b : NativeRun stop t m u) : NativeRun stop s (n+m) u := by
  induction a with
  | done => simpa using b
  | next away step tail ih => simpa [Nat.succ_add] using NativeRun.next away step (ih b)

theorem equal_native {base stop : Address} {s t : Machine}
    {trace : List Discv5.Model.ByteEqual.RISCV64.Observation}
    (away : ∀ site ∈ Discv5.Model.ByteEqual.RISCV64.sites, base + BitVec.ofNat 64 site.offset ≠ stop)
    (run : Discv5.Model.ByteEqual.RISCV64.Replay base s trace t) : NativeRun stop s trace.length t := by
  induction run with
  | done => exact .done _
  | next site member pc fetched decoded retired tail ih =>
    apply NativeRun.next ?_ (.step (convert site.encoding) site.instr ?_ ?_ ?_) ih
    · intro same
      exact away site member (Option.some.inj (pc.symm.trans same))
    · rw [converted_fetch]; exact fetched
    · rw [converted_decode]; exact decoded
    · rw [converted_width, ← equal_retire member]; exact retired

theorem closer_native {base stop : Address} {s t : Machine}
    {trace : List Discv5.Model.Closer.RISCV64.Observation}
    (away : ∀ site ∈ Discv5.Model.Closer.RISCV64.sites, base + BitVec.ofNat 64 site.offset ≠ stop)
    (run : Discv5.Model.Closer.RISCV64.Replay base s trace t) : NativeRun stop s trace.length t := by
  induction run with
  | done => exact .done _
  | next site member pc fetched decoded retired tail ih =>
    apply NativeRun.next ?_ (.step (convert site.encoding) site.instr ?_ ?_ ?_) ih
    · intro same
      exact away site member (Option.some.inj (pc.symm.trans same))
    · rw [converted_fetch]; exact fetched
    · rw [converted_decode]; exact decoded
    · rw [converted_width, ← closer_retire member]; exact retired

theorem copy_native {base stop : Address} {s t : Machine}
    {trace : List Discv5.Copy.RISCV64.Access}
    (away : ∀ site ∈ Discv5.Copy.RISCV64.sites, base + BitVec.ofNat 64 site.offset ≠ stop)
    (run : Discv5.Copy.RISCV64.Retires base s trace t) : NativeRun stop s trace.length t := by
  induction run with
  | done => exact .done _
  | next site member pc fetched decoded retired kept tail ih =>
    apply NativeRun.next ?_ (.step (convert site.encoding) site.instr ?_ ?_ ?_) ih
    · intro same
      exact away site member (Option.some.inj (pc.symm.trans same))
    · rw [converted_fetch]; exact fetched
    · rw [converted_decode]; exact decoded
    · rw [converted_width, ← copy_retire member]; exact retired

theorem find_native {base stop localStop : Address} {s t : Machine}
    {trace : List Discv5.CandidateFind.RISCV64.Event}
    (away : ∀ site ∈ Discv5.CandidateFind.RISCV64.sites, base + BitVec.ofNat 64 site.offset ≠ stop)
    (equalAway : ∀ site ∈ Discv5.Model.ByteEqual.RISCV64.sites,
      Discv5.CandidateFind.RISCV64.target base + BitVec.ofNat 64 site.offset ≠ stop)
    (run : Discv5.CandidateFind.RISCV64.Replay base localStop s trace t) :
    NativeRun stop s trace.length t := by
  induction run with
  | done => exact .done _
  | next site member pc _ fetched decoded retired tail ih =>
    apply NativeRun.next ?_ (.step site.encoding site.instr fetched decoded ?_) ih
    · intro same
      exact away site member (Option.some.inj (pc.symm.trans same))
    · rw [← find_retire member]
      exact retired
  | compare pc _ call resumed tail ih =>
    have child := call.1
    simp only [Discv5.Model.ByteEqual.RISCV64.pc, pc, Option.getD_some] at child
    have joined := (equal_native equalAway child).append ih
    simpa [List.length_append, List.length_map] using joined

private theorem callee_away {p : Discv5.Bucket.RISCV64.Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (callee : Callee) (off : Nat)
    (fits : off < (childCode base callee).size) :
    childPC base callee + BitVec.ofNat 64 off ≠ link s := by
  intro eq
  apply entry.linkOutside
  refine ⟨childCode base callee, child_code_listed base callee, ?_⟩
  rw [← eq]
  exact Discv5.RISCV64.LinkedFetch.offset_in_region
    (entry.textValid _ (child_code_listed base callee)) fits

private theorem find_target (base : Address) :
    Discv5.CandidateFind.RISCV64.target (childPC base .find) = childPC base .equal := by
  simp [Discv5.CandidateFind.RISCV64.target, childPC, Callee.targetDelta,
    BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem child_native {p : Discv5.Bucket.RISCV64.Placement} {s initial final : Machine}
    {base : Address} {trace : List Access} (entry : Entry p s base) (callee : Callee)
    (pc : initial.regs.get? .PC = some (childPC base callee))
    (run : ChildRun base callee initial trace final) : NativeRun (link s) initial trace.length final := by
  cases run with
  | equal done =>
    simp only [List.length_map]
    have child := done.1
    simp only [Discv5.Model.ByteEqual.RISCV64.pc, pc, Option.getD_some] at child
    apply equal_native (base := childPC base .equal) ?_ child
    intro site member
    apply callee_away entry .equal site.offset
    have bound := (Discv5.Model.ByteEqual.RISCV64.site_bounds member).1
    change site.offset < 36
    change site.offset + 4 ≤ 36 at bound
    omega
  | closer done =>
    simp only [List.length_map]
    have child := done.1
    simp only [Discv5.Model.Closer.RISCV64.pc, pc, Option.getD_some] at child
    apply closer_native (base := childPC base .closer) ?_ child
    intro site member
    apply callee_away entry .closer site.offset
    have bound := (Discv5.Model.Closer.RISCV64.site_bounds member).1
    change site.offset < 60
    change site.offset + 4 ≤ 60 at bound
    omega
  | copy done =>
    simp only [List.length_map]
    apply copy_native (base := childPC base .copy) ?_ done.retires
    intro site member
    apply callee_away entry .copy site.offset
    change site.offset < 20
    simp only [Discv5.Copy.RISCV64.sites, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  | find done =>
    simp only [List.length_map]
    apply find_native (base := childPC base .find) ?_ ?_ done.1
    · intro site member
      apply callee_away entry .find site.offset
      have bound := (Discv5.CandidateFind.RISCV64.geometry member).2.2
      change site.offset < 112
      omega
    · intro site member
      rw [find_target]
      apply callee_away entry .equal site.offset
      have bound := (Discv5.Model.ByteEqual.RISCV64.site_bounds member).1
      change site.offset < 36
      change site.offset + 4 ≤ 36 at bound
      omega

theorem replay_native {p : Discv5.Bucket.RISCV64.Placement} {initial s t : Machine}
    {base : Address} {trace : List Access} (entry : Entry p initial base)
    (run : Replay base (link initial) s trace t) : NativeRun (link initial) s trace.length t := by
  induction run with
  | done => exact .done _
  | next i pc away fetched decoded retired tail ih =>
    apply NativeRun.next ?_ (.step (siteAt i).encoding (siteAt i).instr fetched decoded ?_) ih
    · intro same
      exact away (Option.some.inj (pc.symm.trans same))
    · rw [← caller_retire (listed i)]
      exact retired
  | child callee offset linked pc away caller call returned tail ih =>
    have joined := (child_native entry callee pc call).append ih
    simpa [List.length_append] using joined

/-- Two caller replays with equal lengths end in the same native state. This
allows independently constructed trace witnesses to inherit functional facts. -/
theorem Replay.same_length_state {p : Discv5.Bucket.RISCV64.Placement} {initial s t u : Machine}
    {base : Address} {left right : List Access} (entry : Entry p initial base)
    (first : Replay base (link initial) s left t) (second : Replay base (link initial) s right u)
    (sameLength : left.length = right.length) : t = u := by
  have runA := replay_native entry first
  have runB := replay_native entry second
  rw [← sameLength] at runB
  exact runA.same_length runB

/-- The constructed functional execution consists of actual fetched native
steps, and any native prefix extends to that same terminating state. -/
theorem native_reference_progress {p : Discv5.Bucket.RISCV64.Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (checked : Checked) :
    ∃ (trace : List Access) (final : Machine), NativeRun (link s) s trace.length final ∧
      final.regs.get? .PC = some (link s) ∧
      final.regs.get? .x10 = some (if (result p s).1 then 1 else 0) ∧
      active p s final = (result p s).2 ∧
      (∀ u n, NativeRun (link s) s n u → n ≤ trace.length ∧
        ∃ remaining, NativeRun (link s) u remaining final ∧ n + remaining = trace.length) ∧
      (∀ u n, NativeRun (link s) s n u → n < trace.length → ∃ v, NativeStep u v) := by
  obtain ⟨trace, final, run, frame, pc, sp, saved, value, result⟩ := native_reference entry checked
  have native := replay_native entry run
  refine ⟨trace, final, native, pc, value, result, ?_, ?_⟩
  · intro u n walked
    exact ⟨native.prefix_bound walked pc, native.extension walked pc⟩
  · intro u n walked short
    exact native.progress walked pc short

/-- Every completed caller replay reaches the reference result and preserves
its ABI state; the replay is not assumed to be the constructed witness. -/
theorem native_reference_universal {p : Discv5.Bucket.RISCV64.Placement} {s t : Machine}
    {base : Address} {trace : List Access} (entry : Entry p s base) (checked : Checked)
    (run : Replay base (link s) s trace t) (returned : t.regs.get? .PC = some (link s)) :
    Frame p s t ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
      (∀ i < 13, Discv5.Bucket.RISCV64.savedGpr t i = Discv5.Bucket.RISCV64.savedGpr s i) ∧
      t.regs.get? .x10 = some (if (result p s).1 then 1 else 0) ∧ active p s t = (result p s).2 := by
  obtain ⟨expected, final, completed, frame, pc, sp, saved, value, result⟩ := native_reference entry checked
  obtain ⟨same, _⟩ := (replay_native entry completed).unique_finished (replay_native entry run) pc returned
  cases same
  exact ⟨frame, sp, saved, value, result⟩


theorem native_bounded_progress {p : Discv5.Bucket.RISCV64.Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (checked : Checked) :
    ∃ n final, NativeRun (link s) s n final ∧ final.regs.get? .PC = some (link s) ∧
      n ≤ 26000 ∧ (∀ u k, NativeRun (link s) s k u → k ≤ 26000 ∧
        ∃ remaining, NativeRun (link s) u remaining final ∧ k + remaining = n) ∧
      (∀ u k, NativeRun (link s) s k u → k < n → ∃ v, NativeStep u v) := by
  obtain ⟨trace, final, run, pc, bound⟩ := native_bounded_witness entry checked
  have native := replay_native entry run
  refine ⟨trace.length, final, native, pc, bound, ?_, ?_⟩
  · intro u k walked
    exact ⟨Nat.le_trans (native.prefix_bound walked pc) bound, native.extension walked pc⟩
  · intro u k walked short
    exact native.progress walked pc short


theorem native_reference_bounded {p : Discv5.Bucket.RISCV64.Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (checked : Checked) :
    ∃ trace final, Replay base (link s) s trace final ∧ trace.length ≤ 26000 ∧
      final.regs.get? .PC = some (link s) ∧ Frame p s final ∧
      final.regs.get? .x2 = s.regs.get? .x2 ∧
      (∀ i < 13, Discv5.Bucket.RISCV64.savedGpr final i = Discv5.Bucket.RISCV64.savedGpr s i) ∧
      final.regs.get? .x10 = some (if (result p s).1 then 1 else 0) ∧ active p s final = (result p s).2 := by
  obtain ⟨trace, final, run, pc, bound⟩ := native_bounded_witness entry checked
  obtain ⟨frame, sp, saved, result, active⟩ := native_reference_universal entry checked run pc
  exact ⟨trace, final, run, bound, pc, frame, sp, saved, result, active⟩

theorem replay_prefix_bound {p : Discv5.Bucket.RISCV64.Placement} {s t : Machine} {base : Address}
    {trace : List Access} (entry : Entry p s base) (checked : Checked)
    (run : Replay base (link s) s trace t) : trace.length ≤ 26000 := by
  obtain ⟨n, final, complete, pc, bound, _, _⟩ := native_bounded_progress entry checked
  exact Nat.le_trans (complete.prefix_bound (replay_native entry run) pc) bound


theorem completed_same_length_and_state {p : Discv5.Bucket.RISCV64.Placement} {s t u : Machine}
    {base : Address} {first second : List Access} (entry : Entry p s base)
    (left : Replay base (link s) s first t) (right : Replay base (link s) s second u)
    (leftStop : t.regs.get? .PC = some (link s)) (rightStop : u.regs.get? .PC = some (link s)) :
    t = u ∧ first.length = second.length :=
  (replay_native entry left).unique_finished (replay_native entry right) leftStop rightStop

end Discv5.CandidateInsert.RISCV64
