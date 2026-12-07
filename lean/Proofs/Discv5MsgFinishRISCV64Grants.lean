import Proofs.Discv5MsgFinishRISCV64Deterministic
import Proofs.Discv5MsgFinishRISCV64Count
import Requirements.Discv5MsgFinishRISCV64

namespace Discv5.MsgFinish.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine granulesAt)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.Model.ByteEqual.RISCV64 (region_contains_offset)

set_option maxRecDepth 4096
set_option maxHeartbeats 1700000
set_option linter.unusedSimpArgs false

private theorem caller_fetch {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (site : Fin 57) (data : Address) : ∀ f ∈ (event base site data).granules,
      (f.2 = 2 ∨ f.2 = 4) ∧ ∀ i < f.2,
        InputCode base (f.1 + BitVec.ofNat 64 i) ∧ p.executable (f.1 + BitVec.ofNat 64 i) := by
  let off := (siteAt site).offset
  let pc := sitePC base site
  obtain ⟨_, within2, within4⟩ := geometry (site_mem site)
  change off + 2 ≤ 152 at within2
  have baseLimit := entry.callerValid
  change base.toNat + 152 ≤ 2^64 at baseLimit
  have align := entry.alignment
  have pcNat : pc.toNat = base.toNat + off := by
    have small : off < 2^64 := by omega
    have sum : base.toNat + off < 2^64 := by omega
    change (base + BitVec.ofNat 64 off).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt sum]
  intro f hit
  change f ∈ granulesAt pc (siteAt site).encoding at hit
  have hasSpan : (f.2 = 2 ∨ f.2 = 4) ∧ Span (callerCode base) f.1 f.2 := by
    unfold granulesAt at hit
    split at hit
    next aligned =>
      have h : pc.toNat % 4 = 0 := by
        rw [word_aligned_of_toNat] at aligned
        exact of_decide_eq_true aligned
      have o : off % 4 = 0 := by omega
      obtain rfl := List.mem_singleton.mp hit
      exact ⟨.inr rfl, body_span entry.callerValid (within4 (.inl o))⟩
    next _ =>
      cases encoding : (siteAt site).encoding with
      | compressed half =>
        rw [encoding] at hit
        obtain rfl := List.mem_singleton.mp hit
        exact ⟨.inl rfl, body_span entry.callerValid (off := off) (width := 2) (by omega)⟩
      | base word =>
        rw [encoding] at hit
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
        rcases hit with rfl | rfl
        · exact ⟨.inl rfl, body_span entry.callerValid (off := off) (width := 2) (by omega)⟩
        · refine ⟨.inl rfl, ?_⟩
          have full := within4 (.inr (by rw [encoding]; rfl))
          have addr : pc + 2#64 = base + BitVec.ofNat 64 (off + 2) := by
            change base + BitVec.ofNat 64 off + BitVec.ofNat 64 2 = _
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          rw [addr]
          exact body_span entry.callerValid (by omega)
  exact ⟨hasSpan.1, fun i hi => ⟨.inl (hasSpan.2 i hi), entry.platform.execGrant _ (.inl (hasSpan.2 i hi))⟩⟩

theorem pure_event {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (site : Fin 57) (noRead : (event base site).read = none) (noWrite : (event base site).write = none) :
    Granted p s base (event base site) :=
  ⟨caller_fetch entry site 0, fun _ _ h => by rw [noRead] at h; contradiction,
    fun _ _ h => by rw [noWrite] at h; contradiction⟩

private theorem read_event {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (site : Fin 57) (address : Address) (width : Nat) (code : (event base site address).read = some (address, width))
    (noWrite : (event base site address).write = none)
    (loan : ∀ i < width, (input s).Contains (address + BitVec.ofNat 64 i) ∨
      (stack s).Contains (address + BitVec.ofNat 64 i)) :
    Granted p s base (event base site address) := by
  refine ⟨caller_fetch entry site address, ?_, fun _ _ h => by rw [noWrite] at h; contradiction⟩
  intro a w access i hi
  rw [code] at access
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj access)
  exact ⟨loan i hi, entry.platform.readGrant _ (loan i hi)⟩

private theorem write_event {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (site : Fin 57) (address : Address) (width : Nat) (code : (event base site address).write = some (address, width))
    (noRead : (event base site address).read = none) (loan : Span (stack s) address width) :
    Granted p s base (event base site address) := by
  refine ⟨caller_fetch entry site address, fun _ _ h => by rw [noRead] at h; contradiction, ?_⟩
  intro a w access i hi
  rw [code] at access
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj access)
  exact ⟨.inr (loan i hi), entry.platform.writeGrant _ (loan i hi), entry.platform.normal _ (loan i hi)⟩

private theorem spills_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (n : Nat) (fits : n ≤ 13) {e : Access} (member : e ∈ spillsTrace s base n fits) : Granted p s base e := by
  induction n with
  | zero =>
    obtain rfl := List.mem_singleton.mp member
    exact pure_event entry 0 rfl rfl
  | succ n ih =>
    let i : Fin 57 := ⟨n + 1, by omega⟩
    change e ∈ spillsTrace s base n _ ++ [event base i (spillSlot s n)] at member
    rcases List.mem_append.mp member with head | tail
    · exact ih (by omega) head
    · obtain rfl := List.mem_singleton.mp tail
      have inst := (spill_opcode n (by omega) i rfl).2.2
      apply write_event entry i _ 8
      · simp only [event, observe, inst] <;> rfl
      · simp only [event, observe, inst] <;> rfl
      · exact (spill_slot entry n (by omega)).1

theorem restore_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {e : Access} (member : e ∈ exitTrace s base) : Granted p s base e := by
  unfold exitTrace at member
  rcases List.mem_append.mp member with head | tail
  · unfold restoreTrace at head
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp head
    let i : Fin 57 := ⟨42 + n, by have := n.isLt; omega⟩
    have ⟨atOffset, _, inst⟩ := restore_opcode n.val n.isLt i rfl
    have pc : restorePC base n = sitePC base i := by unfold restorePC sitePC; rw [atOffset]
    change Granted p s base (observe (restorePC base n) (siteAt i) (spillSlot s n))
    rw [pc]
    apply read_event entry i _ 8
    · simp only [event, observe, inst] <;> rfl
    · simp only [event, observe, inst] <;> rfl
    · exact fun i hi => .inr ((spill_slot entry n n.isLt).1 i hi)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at tail
    rcases tail with rfl | rfl
    · exact pure_event entry 55 rfl rfl
    · exact pure_event entry 56 rfl rfl

private theorem output_event {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (i : Fin 57) (off width : Nat)
    (write : (event base i (destination s + BitVec.ofNat 64 off)).write =
      some (destination s + BitVec.ofNat 64 off, width))
    (noRead : (event base i (destination s + BitVec.ofNat 64 off)).read = none)
    (fit : off + width ≤ (output s).size) :
    Granted p s base (event base i (destination s + BitVec.ofNat 64 off)) := by
  refine ⟨caller_fetch entry i _, fun _ _ h => by rw [noRead] at h; contradiction, ?_⟩
  intro a w access j hj
  rw [write] at access
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj access)
  have loan := output_span entry off width fit j hj
  exact ⟨.inl loan, entry.platform.outputGrant _ loan, entry.platform.outputOrdinary _ loan⟩

theorem prepare_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {e : Access} (member : e ∈ prepareTrace base s) : Granted p s base e := by
  unfold prepareTrace at member
  rcases List.mem_append.mp member with head | tail
  · exact spills_granted entry 13 (by decide) head
  · have room : 25 ≤ (output s).size := by change 25 ≤ 24 + 1 + _ + _; omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at tail
    rcases tail with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pure_event entry 14 rfl rfl
    · exact pure_event entry 15 rfl rfl
    · exact pure_event entry 16 rfl rfl
    · exact pure_event entry 17 rfl rfl
    · exact pure_event entry 18 rfl rfl
    · exact pure_event entry 19 rfl rfl
    · exact pure_event entry 20 rfl rfl
    · exact pure_event entry 21 rfl rfl
    · exact pure_event entry 22 rfl rfl
    · exact output_event entry 23 16 8 rfl rfl (by omega)
    · exact pure_event entry 24 rfl rfl
    · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
        output_event entry 25 0 8 rfl rfl (by omega)
    · exact pure_event entry 26 rfl rfl
    · exact output_event entry 27 8 8 rfl rfl (by omega)
    · exact pure_event entry 28 rfl rfl
    · exact output_event entry 29 24 1 rfl rfl room
    · exact pure_event entry 30 rfl rfl
    · exact pure_event entry 31 rfl rfl
    · exact pure_event entry 32 rfl rfl

theorem count_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {e : Access} (member : e ∈ countTrace base s) : Granted p s base e := by
  have room : 25 ≤ (output s).size := by change 25 ≤ 24 + 1 + _ + _; omega
  simp only [countTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact pure_event entry 39 rfl rfl
  · exact pure_event entry 40 rfl rfl
  · exact output_event entry 41 16 8 rfl rfl (by omega)

private theorem granule_width {base : Address} {enc : Discv5.LoadBE.RISCV64.Encoding}
    {f : Address × Nat} (listed : f ∈ Discv5.LoadBE.RISCV64.granulesAt base enc) :
    f.2 = 2 ∨ f.2 = 4 := by
  unfold Discv5.LoadBE.RISCV64.granulesAt at listed
  split at listed
  · obtain rfl := List.mem_singleton.mp listed
    exact .inr rfl
  · cases enc <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    · subst f
      exact .inl rfl
    · rcases listed with rfl | rfl <;> exact .inl rfl

private theorem header_width {p : Placement} {s t : Machine} {base : Address}
    {trace : List RLPHeader.RISCV64.Access} (run : RLPHeader.RISCV64.Retires (headerLayout p) base s trace t) :
    ∀ e ∈ trace, ∀ f ∈ e.granules, f.2 = 2 ∨ f.2 = 4 := by
  induction run with
  | done => simp
  | next site _ _ _ _ _ _ _ _ ih =>
    intro e seen f hit
    rcases List.mem_cons.mp seen with rfl | tail
    · exact granule_width hit
    · exact ih e tail f hit

private theorem copy_width {s t : Machine} {base : Address}
    {trace : List Copy.RISCV64.Access} (run : Copy.RISCV64.Retires base s trace t) :
    ∀ e ∈ trace, ∀ f ∈ e.granules, f.2 = 2 ∨ f.2 = 4 := by
  induction run with
  | done => simp
  | next site _ _ _ _ _ _ _ ih =>
    intro e seen f hit
    rcases List.mem_cons.mp seen with rfl | tail
    · exact granule_width hit
    · exact ih e tail f hit

theorem header_granted {p : Placement} {s u t : Machine} {base : Address}
    (head : CheckedHeader) (entry : Entry p s base) (ready : HeaderReady p s u base)
    {trace : List RLPHeader.RISCV64.Access}
    (allowed : RLPHeader.RISCV64.Entry (headerLayout p) (headerChild base u) (headerTarget base))
    (done : RLPHeader.RISCV64.Completed (headerLayout p) (headerTarget base) (headerChild base u) t trace)
    {e : RLPHeader.RISCV64.Access} (seen : e ∈ trace) : Granted p s base (headerAccess e) := by
  obtain ⟨_, text, writes⟩ := (head.memorySafety (headerLayout p) _ (headerTarget base) t trace allowed done).1 e seen
  refine ⟨?_, by simp [headerAccess], ?_⟩
  · intro f listed
    obtain ⟨span, grant⟩ := text f listed
    exact ⟨header_width done.1 e seen f listed, fun i hi => ⟨.inr (.inl (span i hi)), grant i hi⟩⟩
  · intro a width eq i hi
    cases ew : e.write with
    | none => simp [headerAccess, ew] at eq
    | some b =>
      have pair : (b.1, 1) = (a, width) := Option.some.inj (by simpa only [headerAccess, ew, Option.map_some] using eq)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
      have iz : i = 0 := by omega
      subst i
      obtain ⟨hit, write⟩ := writes b.1 b.2 ew
      rw [header_out ready] at hit
      have inside := header_subset entry hit
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
        (show ((output s).Contains b.1 ∨ (stack s).Contains b.1) ∧ p.writable b.1 ∧
          p.ordinary (p.physical b.1) from ⟨.inl inside, write, entry.platform.outputOrdinary _ inside⟩)

theorem copy_granted {p : Placement} {s u t : Machine} {base : Address}
    (callee : CheckedCopy) (entry : Entry p s base) (ready : CopyReady p s u base)
    {trace : List Copy.RISCV64.Access}
    (allowed : Copy.RISCV64.Entry (layout p) (copyTarget base) (copyChild base u))
    (done : Copy.RISCV64.Call (copyTarget base) (copyChild base u) t trace)
    {e : Copy.RISCV64.Access} (seen : e ∈ trace) : Granted p s base (copyAccess e) := by
  let child := copyChild base u
  obtain ⟨dst, src, len, _⟩ := copy_regs ready
  have srcExtent : Copy.RISCV64.input child = input s := by
    change Region.mk ((child.regs.get? .x11).getD 0) ((child.regs.get? .x12).getD 0).toNat = _
    rw [src, len]
    rfl
  have dstExtent : Copy.RISCV64.output child = payloadRegion s := by
    change Region.mk ((child.regs.get? .x10).getD 0) ((child.regs.get? .x12).getD 0).toNat = _
    rw [dst, len]
    rfl
  obtain ⟨text, reads, writes, _⟩ := callee.memorySafety (layout p) (copyTarget base) child t trace allowed done
  refine ⟨?_, ?_, ?_⟩
  · intro f listed
    obtain ⟨span, grant⟩ := text e seen f listed
    exact ⟨copy_width done.retires e seen f listed, fun i hi => ⟨.inr (.inr (span i hi)), grant i hi⟩⟩
  · intro a width eq i hi
    cases er : e.read with
    | none => simp [copyAccess, er] at eq
    | some r =>
      have pair : (r, 1) = (a, width) := Option.some.inj (by simpa only [copyAccess, er, Option.map_some] using eq)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
      have iz : i = 0 := by omega
      subst i
      have found : r ∈ trace.filterMap Copy.RISCV64.Access.read := List.mem_filterMap.mpr ⟨e, seen, er⟩
      obtain ⟨hit, read⟩ := reads r found
      rw [srcExtent] at hit
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
        (show ((input s).Contains r ∨ (stack s).Contains r) ∧ p.readable r from ⟨.inl hit, read⟩)
  · intro a width eq i hi
    cases ew : e.write with
    | none => simp [copyAccess, ew] at eq
    | some w =>
      have pair : (w, 1) = (a, width) := Option.some.inj (by simpa only [copyAccess, ew, Option.map_some] using eq)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
      have iz : i = 0 := by omega
      subst i
      have found : w ∈ trace.filterMap Copy.RISCV64.Access.write := List.mem_filterMap.mpr ⟨e, seen, ew⟩
      obtain ⟨hit, write⟩ := writes w found
      rw [dstExtent] at hit
      have inside := payload_subset entry hit
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
        (show ((output s).Contains w ∨ (stack s).Contains w) ∧ p.writable w ∧
          p.ordinary (p.physical w) from ⟨.inl inside, write, entry.platform.outputOrdinary _ inside⟩)

end Discv5.MsgFinish.RISCV64
