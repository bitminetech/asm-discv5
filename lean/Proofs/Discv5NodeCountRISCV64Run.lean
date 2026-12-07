import Proofs.Discv5NodeCountRISCV64Round

namespace Discv5.Model.NodeCount.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.Reference.NodeCount
open Discv5.LoadBE.RISCV64 (Machine Site)

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def startTrace (s : Machine) : List Observation :=
  observationAt (pc s) (siteAt 0) (some (scratchRead s, 8)) ::
    noReads (pc s) [1, 2, 3, 4, 5, 6, 7]

set_option linter.unusedSimpArgs false in
theorem prologue {mapping : LinuxMapping} {s : Machine} {context table : Region}
    (env : ReplayEnvironment mapping s (pc s) context table)
    (start : Cursor s (pc s) 0 s)
    (s0 : s.regs.get? .x10 = some (scratch s)) (s1 : s.regs.get? .x11 = some (bucket s))
    (s2 : s.regs.get? .x12 = some (kind s))
    (valid : authorizes context table (scratchRead s) 8)
    (aligned : (scratchRead s).toNat % 8 = 0) :
    ∃ t, FramedReplay (pc s) s (startTrace s) t ∧ Cursor s (pc s) 8 t ∧
      RoundRegs t (tableBase mapping s) (bucket s) (kind s) 0 {} := by
  let base := pc s
  let stateAddress := mappedBytes mapping (scratchRead s) 8
  have h0 := write0 env start (scratch s) s0 valid aligned
  let t0 := writeAdvanced base 0 s .x5 stateAddress
  have c0 : Cursor s base 1 t0 := h0.2
  have h1 := write1 env c0
  let t1 := writeAdvanced base 1 t0 .x17 4096#64
  have c1 : Cursor s base 2 t1 := h1.2
  have reg17 : t1.regs.get? .x17 = some 4096#64 := written_read_next _ _ _ _ _ (by decide)
  have h2 := write2 env c1 _ reg17
  let t2 := writeAdvanced base 2 t1 .x17 2096#64
  have c2 : Cursor s base 3 t2 := h2.2
  have reg17' : t2.regs.get? .x17 = some 2096#64 := written_read_next _ _ _ _ _ (by decide)
  have reg5 : t2.regs.get? .x5 = some stateAddress := by
    simp [t2, t1, t0, written_read_other, written_read_next]
  have h3 := write3 env c2 _ reg5 _ reg17'
  let t3 := writeAdvanced base 3 t2 .x6 (tableBase mapping s)
  have c3 : Cursor s base 4 t3 := h3.2
  have h4 := write4 env c3
  let t4 := writeAdvanced base 4 t3 .x7 442#64
  have c4 : Cursor s base 5 t4 := h4.2
  have h5 := write5 env c4
  let t5 := writeAdvanced base 5 t4 .x10 0#64
  have c5 : Cursor s base 6 t5 := h5.2
  have h6 := write6 env c5
  let t6 := writeAdvanced base 6 t5 .x28 0#64
  have c6 : Cursor s base 7 t6 := h6.2
  have h7 := write7 env c6
  refine ⟨_, h0.1.trans (h1.1.trans (h2.1.trans (h3.1.trans (h4.1.trans (h5.1.trans (h6.1.trans h7.1)))))), h7.2, ?_⟩
  constructor <;>
    simp [t6, t5, t4, t3, t2, t1, t0, slotAddress, slotSize, slots, resultAddress,
      written_read_next, written_read_other] <;> first | exact s1 | exact s2

theorem slot_advance (table : Address) (i : Nat) :
    slotAddress table i + 448#64 = slotAddress table (i + 1) := by
  unfold slotAddress slotSize
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem remaining_sub (i : Nat) (inside : i < slots) :
    BitVec.ofNat 64 (slots - i) + (-1#64) = BitVec.ofNat 64 (slots - (i + 1)) := by
  rw [← BitVec.sub_eq_add_neg]
  apply BitVec.eq_of_toNat_eq
  unfold slots at *
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

def nextSite (i : Nat) : Fin 28 := if i + 1 = slots then 25 else 8

set_option linter.unusedSimpArgs false in
theorem advanceRound {mapping : LinuxMapping} {initial s : Machine} {base root bucket kind : Address}
    {context table : Region} {i : Nat} {acc : Result}
    (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 22 s) (regs : RoundRegs s root bucket kind i acc) (inside : i < slots) :
    ∃ t, FramedReplay base s (noReads base [22, 23, 24]) t ∧
      Cursor initial base (nextSite i) t ∧ RoundRegs t root bucket kind (i + 1) acc := by
  have h22 := write22 env start _ regs.index
  let t22 := writeAdvanced base 22 s .x6 (slotAddress root (i + 1))
  have c22 : Cursor initial base 23 t22 := by simpa only [t22, slot_advance] using h22.2
  have h22' : FramedReplay base s [observationAt base (siteAt 22) none] t22 := by
    simpa only [t22, slot_advance] using h22.1
  have counter : t22.regs.get? .x7 = some (BitVec.ofNat 64 (slots - i)) := by
    simp [t22, written_read_other]
    exact regs.remaining
  have h23 := write23 env c22 _ counter
  let t23 := writeAdvanced base 23 t22 .x7 (BitVec.ofNat 64 (slots - (i + 1)))
  have c23 : Cursor initial base 24 t23 := by simpa only [remaining_sub i inside] using h23.2
  have h23' : FramedReplay base t22 [observationAt base (siteAt 23) none] t23 := by
    simpa only [remaining_sub i inside] using h23.1
  have counter' : t23.regs.get? .x7 = some (BitVec.ofNat 64 (slots - (i + 1))) :=
    written_read_next _ _ _ _ _ (by decide)
  have b24 := branch24 env c23 _ counter'
  have zero : BitVec.ofNat 64 (slots - (i + 1)) = 0#64 ↔ i + 1 = slots := by
    have inside' : i < 442 := inside
    have atMost : slots - (i + 1) < 2^64 := by unfold slots; omega
    constructor
    · intro h
      have v := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt atMost] at v
      unfold slots at *
      omega
    · intro h
      rw [h, Nat.sub_self]
  by_cases last : i + 1 = slots
  · have noBranch : ¬ (BitVec.ofNat 64 (slots - (i + 1)) ≠ 0#64) :=
      fun different => different (zero.mpr last)
    simp only [if_neg noBranch] at b24
    refine ⟨_, h22'.trans (h23'.trans b24.1), by simpa only [nextSite, last, if_true] using b24.2, ?_⟩
    constructor <;> simp [t23, t22, written_read_next, written_read_other, advanced_read] <;>
      first | exact regs.tally | exact regs.free | exact regs.oldest |
        exact regs.bucketReg | exact regs.kindReg
  · have taken : BitVec.ofNat 64 (slots - (i + 1)) ≠ 0#64 :=
      fun eq => last (zero.mp eq)
    simp only [if_pos taken] at b24
    refine ⟨_, h22'.trans (h23'.trans b24.1), by simpa only [nextSite, last, if_false] using b24.2, ?_⟩
    constructor <;> simp [t23, t22, written_read_next, written_read_other, branched_read] <;>
      first | exact regs.tally | exact regs.free | exact regs.oldest |
        exact regs.bucketReg | exact regs.kindReg

theorem free_index {data : Nat → Slot} {bucket kind : Address} {i old : Nat}
    (h : (scanSlots data bucket kind i).free = some old) : old < i := by
  rw [prefix_free] at h
  exact List.mem_range.mp (List.mem_of_find?_eq_some h)

theorem oldest_index {data : Nat → Slot} {bucket kind : Address} {i old : Nat}
    (h : (scanSlots data bucket kind i).oldest = some old) : old < i := by
  have spec := prefix_oldest data bucket kind i
  rw [h] at spec
  exact spec.1

structure TableLease (context table : Region) (root : Address) : Prop where
  marker : ∀ i < slots, authorizes context table (slotAddress root i + 104#64) 1
  bucket : ∀ i < slots, authorizes context table (slotAddress root i + 105#64) 1
  added : ∀ i < slots, authorizes context table (slotAddress root i + 120#64) 8 ∧
    (slotAddress root i + 120#64).toNat % 8 = 0
  nonzero : ∀ i < slots, slotAddress root i ≠ 0#64

def roundTrace (base table : Address) (data : Nat → Slot) (bucket kind : Address) (i : Nat) :=
  scanBodyTrace base table data bucket kind i (scanSlots data bucket kind i) ++
    noReads base [22, 23, 24]

def scanTrace (base table : Address) (data : Nat → Slot) (bucket kind : Address) (i fuel : Nat) :
    List Observation :=
  match fuel with
  | 0 => []
  | fuel + 1 => roundTrace base table data bucket kind i ++
      scanTrace base table data bucket kind (i + 1) fuel

theorem scan_to_end {mapping : LinuxMapping} {initial s : Machine} {base root bucket kind : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (i fuel : Nat) (sum : i + fuel = slots)
    (start : Cursor initial base (if fuel = 0 then 25 else 8) s)
    (lease : TableLease context table root)
    (regs : RoundRegs s root bucket kind i (scanSlots (slotAt mapping root) bucket kind i)) :
    ∃ t, FramedReplay base s (scanTrace base root (slotAt mapping root) bucket kind i fuel) t ∧
      Cursor initial base 25 t ∧ RoundRegs t root bucket kind slots (count (slotAt mapping root) bucket kind) := by
  induction fuel generalizing i s with
  | zero =>
    have final : i = slots := by omega
    subst i
    exact ⟨s, .done s, start, regs⟩
  | succ fuel ih =>
    have inside : i < slots := by omega
    have cursor : Cursor initial base 8 s := start
    have body := scan_body env cursor regs
      (lease.marker i inside) (lease.bucket i inside) (lease.added i inside).1 (lease.added i inside).2
      (fun old older => lease.added old (Nat.lt_trans (oldest_index older) inside))
      (fun old earlier => lease.nonzero old (Nat.lt_trans (free_index earlier) inside))
      (fun old older => lease.nonzero old (Nat.lt_trans (oldest_index older) inside))
    obtain ⟨mid, bodyReplay, midCursor, midRegs⟩ := body
    obtain ⟨next, advance, nextCursor, nextRegs⟩ := advanceRound env midCursor midRegs inside
    have cursorNext : Cursor initial base (if fuel = 0 then 25 else 8) next := by
      have same : (i + 1 = slots) ↔ fuel = 0 := by omega
      simpa only [nextSite, same] using nextCursor
    rw [← prefix_succ] at nextRegs
    obtain ⟨final, suffix, finalCursor, finalRegs⟩ := ih (i + 1) (by omega) cursorNext nextRegs
    exact ⟨final, (bodyReplay.trans advance).trans suffix, finalCursor, finalRegs⟩

set_option linter.unusedSimpArgs false in
theorem epilogue {mapping : LinuxMapping} {initial s : Machine} {base root bucket kind target : Address}
    {context table : Region} {acc : Result} (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 25 s) (regs : RoundRegs s root bucket kind slots acc)
    (linkKnown : initial.regs.get? .x1 = some target)
    (aligned : Sail.BitVec.access target 0 = 0#1) :
    ∃ final, FramedReplay base s (noReads base [25, 26, 27]) final ∧
      final.regs.get? .PC = some target ∧
      final.regs.get? .x10 = some (BitVec.ofNat 64 acc.count) ∧
      final.regs.get? .x11 = some (resultAddress root acc.free) ∧
      final.regs.get? .x12 = some (resultAddress root acc.oldest) := by
  have h25 := write25 env start _ regs.free
  let t25 := writeAdvanced base 25 s .x11 (resultAddress root acc.free)
  have c25 : Cursor initial base 26 t25 := h25.2
  have old : t25.regs.get? .x29 = some (resultAddress root acc.oldest) := by
    simp [t25, written_read_other]
    exact regs.oldest
  have h26 := write26 env c25 _ old
  let t26 := writeAdvanced base 26 t25 .x12 (resultAddress root acc.oldest)
  have c26 : Cursor initial base 27 t26 := h26.2
  let ready := prepared base 27 t26
  have link : ready.regs.get? .x1 = some target :=
    (prepared_read base 27 t26 .x1 (by decide)).trans
      ((c26.frame.registers .x1 (by decide)).trans linkKnown)
  obtain ⟨compressed, noLandingPad⟩ := env.platform.profile ready
    (c26.frame.trans (prepared_preserves base 27 t26))
  have execution := run_return ready target (sequentialTarget base 27) link
    (read_put t26 .nextPC _) aligned compressed noLandingPad
  obtain ⟨h27, done⟩ := c26.retired env target execution
  refine ⟨_, h25.1.trans (h26.1.trans h27), done, ?_, ?_, ?_⟩
  · simp [t26, t25, branched_read, written_read_other]
    exact regs.tally
  · simp [t26, t25, branched_read, written_read_other, written_read_next]
  · simp [t26, t25, branched_read, written_read_next]

end Discv5.Model.NodeCount.RISCV64
