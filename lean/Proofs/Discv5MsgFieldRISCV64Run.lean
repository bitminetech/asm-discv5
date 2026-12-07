import Proofs.Discv5MsgFieldRISCV64Step
import Proofs.Discv5MsgField

namespace Discv5.Model.MsgField.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.Reference.MsgField
open Discv5.LoadBE.RISCV64 (Machine Site Encoding)

set_option maxRecDepth 20000
set_option maxHeartbeats 1300000

def noReads (base : Address) (sites : List (Fin 19)) : List Observation :=
  sites.map (fun site => observationAt base (siteAt site) none)

def startTrace (mapping : LinuxMapping) (s : Machine) : List Observation :=
  noReads (pc s) [0, 1, 2] ++
    [observationAt (pc s) (siteAt 3) (some (header s + 8#64, 8))] ++ noReads (pc s) [4] ++
    [observationAt (pc s) (siteAt 5) (some (tableBase mapping s + 24#64, 8))] ++ noReads (pc s) [6]

def loopTrace (base table : Address) (i : Nat) : List Nat → Nat → List Observation
  | [], _ => noReads base [7, 15, 16]
  | _ :: _, 0 => noReads base [7, 8, 9, 10, 17, 18]
  | width :: rest, k+1 => noReads base [7, 8, 9, 10, 11] ++
      [observationAt base (siteAt 12) (some (recordAddress table i + 24#64, 8))] ++
      noReads base [13, 14] ++ loopTrace base table (i+width) rest k

structure LoopRegs (s : Machine) (table : Address) (total index k : Nat) : Prop where
  tableReg : s.regs.get? .x5 = some table
  limit : s.regs.get? .x7 = some (BitVec.ofNat 64 total)
  record : s.regs.get? .x6 = some (BitVec.ofNat 64 index)
  wanted : s.regs.get? .x11 = some (BitVec.ofNat 64 k)

set_option linter.unusedSimpArgs false in
theorem prologue {mapping : LinuxMapping} {s : Machine} {context table : Region}
    (env : ReplayEnvironment mapping s (pc s) context table) (start : Cursor s (pc s) 0 s)
    (scratchReg : s.regs.get? .x10 = some (scratch s))
    (indexReg : s.regs.get? .x11 = some (argument s)) (total : Nat)
    (offsetRead : authorizes context table (header s + 8#64) 8)
    (offsetAligned : (header s + 8#64).toNat % 8 = 0)
    (rootRead : authorizes context table (tableBase mapping s + 24#64) 8)
    (rootAligned : (tableBase mapping s + 24#64).toNat % 8 = 0)
    (rootCount : subtreeCount mapping (tableBase mapping s) 0 = BitVec.ofNat 64 total) :
    ∃ t, FramedReplay (pc s) s (startTrace mapping s) t ∧ Cursor s (pc s) 7 t ∧
      LoopRegs t (tableBase mapping s) total 1 (argument s).toNat := by
  let base := pc s
  have h0 := write0 env start
  let t0 := writeAdvanced base 0 s .x17 24576#64
  have c0 : Cursor s base 1 t0 := h0.2
  have r17 : t0.regs.get? .x17 = some 24576#64 := written_read_next _ _ _ _ _ (by decide)
  have h1 := write1 env c0 _ r17
  let t1 := writeAdvanced base 1 t0 .x17 23776#64
  have c1 : Cursor s base 2 t1 := h1.2
  have r17' : t1.regs.get? .x17 = some 23776#64 := written_read_next _ _ _ _ _ (by decide)
  have r10 : t1.regs.get? .x10 = some (scratch s) := by
    simp [t1, t0, written_read_other]
    exact scratchReg
  have h2 := write2 env c1 _ r10 _ r17'
  let t2 := writeAdvanced base 2 t1 .x5 (header s)
  have c2 : Cursor s base 3 t2 := h2.2
  have r5 : t2.regs.get? .x5 = some (header s) := written_read_next _ _ _ _ _ (by decide)
  have h3 := write3 env c2 _ r5 offsetRead offsetAligned
  let t3 := writeAdvanced base 3 t2 .x6 (relativeRecords mapping s)
  have c3 : Cursor s base 4 t3 := h3.2
  have r5' : t3.regs.get? .x5 = some (header s) :=
    (written_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r5
  have r6 : t3.regs.get? .x6 = some (relativeRecords mapping s) := written_read_next _ _ _ _ _ (by decide)
  have h4 := write4 env c3 _ r5' _ r6
  let t4 := writeAdvanced base 4 t3 .x5 (tableBase mapping s)
  have c4 : Cursor s base 5 t4 := h4.2
  have r5'' : t4.regs.get? .x5 = some (tableBase mapping s) := written_read_next _ _ _ _ _ (by decide)
  have h5 := write5 env c4 _ r5'' rootRead rootAligned
  have rootWord : mappedBytes mapping (tableBase mapping s + 24#64) 8 = BitVec.ofNat 64 total := by
    simpa [subtreeCount, recordAddress] using rootCount
  let t5 := writeAdvanced base 5 t4 .x7 (BitVec.ofNat 64 total)
  have h5' : FramedReplay base t4
      [observationAt base (siteAt 5) (some (tableBase mapping s + 24#64, 8))] t5 ∧ Cursor s base 6 t5 := by
    simpa only [rootWord] using h5
  have h6 := write6 env h5'.2
  refine ⟨_, h0.1.trans (h1.1.trans (h2.1.trans (h3.1.trans (h4.1.trans (h5'.1.trans h6.1))))), h6.2, ?_⟩
  constructor <;>
    simp [t5, t4, t3, t2, t1, t0, written_read_other, written_read_next] <;>
    exact indexReg

theorem returnAt {mapping : LinuxMapping} {initial s : Machine} {base target : Address}
    {context table : Region} {site : Fin 19}
    (env : ReplayEnvironment mapping initial base context table) (start : Cursor initial base site s)
    (instruction : (siteAt site).scalar = .JALR (0, r 1, r 0))
    (silent : observe base (siteAt site) s = observationAt base (siteAt site) none)
    (linkKnown : initial.regs.get? .x1 = some target)
    (alignment : Sail.BitVec.access target 0 = 0#1) :
    let final := branchTo base site s target
    FramedReplay base s [observationAt base (siteAt site) none] final ∧
      final.regs.get? .PC = some target := by
  let ready := prepared base site s
  have link : ready.regs.get? .x1 = some target :=
    (prepared_read base site s .x1 (by decide)).trans ((start.frame.registers .x1 (by decide)).trans linkKnown)
  obtain ⟨compressed, noPad⟩ := env.platform.profile ready
    (start.frame.trans (prepared_preserves base site s))
  have evaluated : (executeScalar (siteAt site).scalar).run ready =
      .ok (.Retire_Success ()) (put ready .nextPC target) := by
    rw [instruction]
    exact run_return ready target (sequentialTarget base site) link
      (read_put s .nextPC _) alignment compressed noPad
  have out := start.retired env target evaluated
  rw [silent] at out
  exact out

set_option linter.unusedSimpArgs false in
theorem walk {mapping : LinuxMapping} {initial s : Machine} {base root target : Address}
    {context table : Region} {total : Nat}
    (env : ReplayEnvironment mapping initial base context table)
    (spans : List Nat) (i k : Nat) (within : i + spans.sum = total)
    (bounded : total ≤ capacity) (indexBound : k < 2^64) (positive : ∀ n ∈ spans, 0 < n)
    (readable : ∀ j < total, authorizes context table (recordAddress root j + 24#64) 8 ∧
      (recordAddress root j + 24#64).toNat % 8 = 0)
    (encoded : EncodedTail (subtreeCount mapping root) i spans)
    (start : Cursor initial base 7 s) (regs : LoopRegs s root total i k)
    (linkKnown : initial.regs.get? .x1 = some target)
    (alignment : Sail.BitVec.access target 0 = 0#1) :
    ∃ t, FramedReplay base s (loopTrace base root i spans k) t ∧
      t.regs.get? .PC = some target ∧
      t.regs.get? .x10 = some (((select i spans k).map (recordAddress root)).getD 0) := by
  induction spans generalizing i k s with
  | nil =>
    have done : i = total := by simpa using within
    have h7 := branch7 env start _ regs.record _ regs.limit
    simp only [done, Nat.le_refl, if_true] at h7
    have h15 := write15 env h7.2
    have h16 := returnAt env h15.2 rfl rfl linkKnown alignment
    have run := h7.1.trans (h15.1.trans h16.1)
    simp only [List.cons_append, List.nil_append] at run
    rw [← show loopTrace base root i [] k =
      [observationAt base (siteAt 7) none, observationAt base (siteAt 15) none,
       observationAt base (siteAt 16) none] by simp [loopTrace, noReads]] at run
    refine ⟨_, run, h16.2, ?_⟩
    simp [select, branched_read, written_read_next]
  | cons width tail ih =>
    have widthPositive := positive width List.mem_cons_self
    have inside : i < total := by simp only [List.sum_cons] at within; omega
    have totalSmall : total < 2^64 := by unfold capacity at bounded; omega
    have iSmall : i < 2^64 := by omega
    have falls : ¬ (BitVec.ofNat 64 total).toNat ≤ (BitVec.ofNat 64 i).toNat := by
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt iSmall, Nat.mod_eq_of_lt totalSmall]
      omega
    have h7 := branch7 env start _ regs.record _ regs.limit
    simp only [if_neg falls] at h7
    let t7 := advanced base 7 s
    have c7 : Cursor initial base 8 t7 := h7.2
    have r6 : t7.regs.get? .x6 = some (BitVec.ofNat 64 i) := by
      simp [t7, advanced_read]
      exact regs.record
    have h8 := write8 env c7 _ r6
    let t8 := writeAdvanced base 8 t7 .x28 (BitVec.ofNat 64 i <<< (5 : Nat))
    have c8 : Cursor initial base 9 t8 := h8.2
    have r28 : t8.regs.get? .x28 = some (BitVec.ofNat 64 i <<< (5 : Nat)) :=
      written_read_next _ _ _ _ _ (by decide)
    have r5 : t8.regs.get? .x5 = some root := by
      simp [t8, t7, written_read_other, advanced_read]
      exact regs.tableReg
    have h9 := write9 env c8 _ r28 _ r5
    have address : (BitVec.ofNat 64 i <<< (5 : Nat)) + root = recordAddress root i :=
      (BitVec.add_comm _ _).trans (addr_exact root i)
    let t9 := writeAdvanced base 9 t8 .x28 (recordAddress root i)
    have h9' : FramedReplay base t8 [observationAt base (siteAt 9) none] t9 ∧ Cursor initial base 10 t9 := by
      simpa only [address] using h9
    have wanted : t9.regs.get? .x11 = some (BitVec.ofNat 64 k) := by
      simp [t9, t8, t7, written_read_other, advanced_read]
      exact regs.wanted
    have h10 := branch10 env h9'.2 _ wanted
    cases k with
    | zero =>
      simp only [if_true] at h10
      let t10 := branchTo base 10 t9 (sitePC base 17)
      have c10 : Cursor initial base 17 t10 := h10.2
      have found : t10.regs.get? .x28 = some (recordAddress root i) := by
        simp [t10, t9, branched_read, written_read_next]
      have h17 := write17 env c10 _ found
      have h18 := returnAt env h17.2 rfl rfl linkKnown alignment
      refine ⟨_, h7.1.trans (h8.1.trans (h9'.1.trans (h10.1.trans (h17.1.trans h18.1)))), h18.2, ?_⟩
      simp [select, branched_read, written_read_next]
    | succ k =>
      have nonzero : BitVec.ofNat 64 (k+1) ≠ 0#64 := by
        intro eq
        have v := congrArg BitVec.toNat eq
        change (k+1) % 2^64 = 0 at v
        rw [Nat.mod_eq_of_lt indexBound] at v
        omega
      simp only [if_neg nonzero] at h10
      let t10 := advanced base 10 t9
      have c10 : Cursor initial base 11 t10 := h10.2
      have wanted' : t10.regs.get? .x11 = some (BitVec.ofNat 64 (k+1)) := by
        simp [t10, advanced_read]
        exact wanted
      have h11 := write11 env c10 _ wanted'
      have decrement : BitVec.ofNat 64 (k+1) + (-1#64) = BitVec.ofNat 64 k := by
        rw [← BitVec.sub_eq_add_neg]
        exact dec_exact (k+1) (by omega)
      let t11 := writeAdvanced base 11 t10 .x11 (BitVec.ofNat 64 k)
      have h11' : FramedReplay base t10 [observationAt base (siteAt 11) none] t11 ∧ Cursor initial base 12 t11 := by
        simpa only [decrement] using h11
      have found : t11.regs.get? .x28 = some (recordAddress root i) := by
        simp [t11, t10, t9, written_read_other, advanced_read, written_read_next]
      have h12 := write12 env h11'.2 _ found (readable i inside).1 (readable i inside).2
      let t12 := writeAdvanced base 12 t11 .x29 (BitVec.ofNat 64 width)
      have widthWord : mappedBytes mapping (recordAddress root i + 24#64) 8 = BitVec.ofNat 64 width := encoded.1
      have h12' : FramedReplay base t11
          [observationAt base (siteAt 12) (some (recordAddress root i + 24#64, 8))] t12 ∧
            Cursor initial base 13 t12 := by
        simpa only [widthWord] using h12
      have current : t12.regs.get? .x6 = some (BitVec.ofNat 64 i) := by
        simp [t12, t11, t10, t9, t8, t7, written_read_other, advanced_read]
        exact regs.record
      have rwid : t12.regs.get? .x29 = some (BitVec.ofNat 64 width) :=
        written_read_next _ _ _ _ _ (by decide)
      have h13 := write13 env h12'.2 _ current _ rwid
      let t13 := writeAdvanced base 13 t12 .x6 (BitVec.ofNat 64 (i+width))
      have h13' : FramedReplay base t12 [observationAt base (siteAt 13) none] t13 ∧ Cursor initial base 14 t13 := by
        simpa only [advance_exact] using h13
      have h14 := jump14 env h13'.2
      let next := branchTo base 14 t13 (sitePC base 7)
      have nextRegs : LoopRegs next root total (i+width) k := by
        constructor <;>
          simp [next, t13, t12, t11, t10, t9, t8, t7, written_read_other, written_read_next,
            branched_read, advanced_read] <;>
          first | exact regs.tableReg | exact regs.limit
      have tailCount : i + width + tail.sum = total := by simpa [Nat.add_assoc] using within
      obtain ⟨final, rest, returned, value⟩ := ih (i+width) k tailCount (by omega)
        (fun n found => positive n (List.mem_cons_of_mem _ found)) encoded.2 h14.2 nextRegs
      have prefixRun := h7.1.trans (h8.1.trans (h9'.1.trans (h10.1.trans (h11'.1.trans
        (h12'.1.trans (h13'.1.trans h14.1))))))
      exact ⟨final, prefixRun.trans rest, returned, value⟩

end Discv5.Model.MsgField.RISCV64
