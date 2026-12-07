import Proofs.Discv5ItemUIntRISCV64Replay
import Proofs.Discv5LoadBE

set_option linter.unusedSimpArgs false

namespace Discv5.ItemUInt.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement codeView virtualMemory)

private theorem readBytes_length (mapping : LinuxMapping) (addr : Address) (n : Nat) :
    (readBytes mapping addr n).length = n := by
  induction n generalizing addr with
  | zero => rfl
  | succ n ih => simp [readBytes, ih]

private theorem toNat_ofNat_small (n : Nat) (small : n ≤ 8) : (BitVec.ofNat 64 n).toNat = n :=
  by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem count_decrement (n : Nat) :
    BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

private theorem input_next (addr : Address) (i : Nat) :
    addr + BitVec.ofNat 64 i + 1#64 = addr + BitVec.ofNat 64 (i + 1) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

def loopTrace (base addr : Address) : Nat → List Access
  | 0 => []
  | n + 1 =>
      [event base 18 (some (addr, 1)), event base 19, event base 20, event base 21,
        event base 22, event base 23] ++ loopTrace base (addr + 1#64) n

theorem loopTrace_length (base addr : Address) (n : Nat) :
    (loopTrace base addr n).length = n * 6 := by
  induction n generalizing addr with
  | zero => rfl
  | succ n ih => simp [loopTrace, ih]; omega

private theorem zero_extend_nonzero (b : BitVec 8) (nonzero : b ≠ 0#8) :
    b.zeroExtend 64 ≠ 0#64 := by
  intro bad
  apply nonzero
  have h := congrArg (·.truncate 8) bad
  simpa [BitVec.zeroExtend] using h

set_option maxHeartbeats 4000000 in
private theorem loop {layout : Placement} {initial : Machine} {base : Address}
    (entry : Entry layout initial base) (parsed : parsedBytes layout initial)
    (n : Nat) (positive : 0 < n) :
    ∀ (i : Nat), i + n ≤ (length layout initial).toNat →
    ∀ (s : Machine) (v : Address), Kept initial s →
      s.regs.get? .PC = some (base + 56#64) →
      s.regs.get? .x6 = some (BitVec.ofNat 64 n) →
      s.regs.get? .x28 = some (payloadAddress layout initial + BitVec.ofNat 64 i) →
      s.regs.get? .x10 = some v →
      ∃ t, Retires base s (loopTrace base (payloadAddress layout initial + BitVec.ofNat 64 i) n) t ∧
        t.regs.get? .PC = some (base + 74#64) ∧
        t.regs.get? .x11 = s.regs.get? .x11 ∧
        t.regs.get? .x10 = some (Discv5.LoadBE.accumulate v
          ((readBytes (codeView layout initial) (payloadAddress layout initial + BitVec.ofNat 64 i) n).map UInt8.ofBitVec)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    intro i within s v env pc count ptr accumulator
    let addr := payloadAddress layout initial + BitVec.ofNat 64 i
    let byte := (codeView layout initial).byteAt addr
    let low := byte.zeroExtend 64
    let nextValue := (v <<< 8) ||| low
    let a := advance s (base + 60#64) .x29 low
    have ra := step_load_loop_byte entry env addr pc ptr (.payload parsed i (by omega))
    have ea := env.trans ra.keeps
    let b := advance a (base + 62#64) .x10 (v <<< 8)
    have va : a.regs.get? .x10 = some v :=
      (advance_other _ _ .x29 .x10 low (by decide) (by decide) (by decide)).trans accumulator
    have rb := step_shift entry ea v (advance_pc _ _ _ _) va
    have eb := ea.trans rb.keeps
    let c := advance b (base + 66#64) .x10 nextValue
    have lowb : b.regs.get? .x29 = some low :=
      (advance_other _ _ .x10 .x29 _ (by decide) (by decide) (by decide)).trans
        (advance_written _ _ .x29 low (by decide))
    have rc := step_merge entry eb (v <<< 8) low (advance_pc _ _ _ _)
      (advance_written _ _ .x10 _ (by decide)) lowb
    have ec := eb.trans rc.keeps
    let d := advance c (base + 68#64) .x28 (addr + 1#64)
    have ptrc : c.regs.get? .x28 = some addr := by
      unfold c b a
      rw [advance_other _ _ .x10 .x28 _ (by decide) (by decide) (by decide),
        advance_other _ _ .x10 .x28 _ (by decide) (by decide) (by decide),
        advance_other _ _ .x29 .x28 _ (by decide) (by decide) (by decide)]
      exact ptr
    have rd := step_increment entry ec addr (advance_pc _ _ _ _) ptrc
    have ed := ec.trans rd.keeps
    let e := advance d (base + 70#64) .x6 (BitVec.ofNat 64 (n + 1) - 1#64)
    have countd : d.regs.get? .x6 = some (BitVec.ofNat 64 (n + 1)) := by
      unfold d c b a
      rw [advance_other _ _ .x28 .x6 _ (by decide) (by decide) (by decide),
        advance_other _ _ .x10 .x6 _ (by decide) (by decide) (by decide),
        advance_other _ _ .x10 .x6 _ (by decide) (by decide) (by decide),
        advance_other _ _ .x29 .x6 _ (by decide) (by decide) (by decide)]
      exact count
    have re := step_decrement entry ed _ (advance_pc _ _ _ _) countd
    have ee := ed.trans re.keeps
    let f := branched e (base + 74#64) (base + 56#64) (decide (BitVec.ofNat 64 n ≠ 0#64))
    have counte : e.regs.get? .x6 = some (BitVec.ofNat 64 n) := by
      rw [show e.regs.get? .x6 = _ from advance_written _ _ .x6 _ (by decide), count_decrement]
    have rf := step_repeat entry ee _ (advance_pc _ _ _ _) counte
    have run := ra.trans (rb.trans (rc.trans (rd.trans (re.trans rf))))
    have envf := env.trans run.keeps
    have pcF : f.regs.get? .PC = some (if BitVec.ofNat 64 n ≠ 0#64 then base + 56#64 else base + 74#64) := by
      simpa only [decide_eq_true_eq] using branch_pc e (base + 74#64) (base + 56#64) (decide (BitVec.ofNat 64 n ≠ 0#64))
    have countF : f.regs.get? .x6 = some (BitVec.ofNat 64 n) :=
      (branch_other _ _ _ _ .x6 (by decide) (by decide)).trans counte
    have ptrF : f.regs.get? .x28 = some (addr + 1#64) :=
      (branch_other _ _ _ _ .x28 (by decide) (by decide)).trans
        ((advance_other _ _ .x6 .x28 _ (by decide) (by decide) (by decide)).trans
          (advance_written _ _ .x28 _ (by decide)))
    have valF : f.regs.get? .x10 = some nextValue :=
      (branch_other _ _ _ _ .x10 (by decide) (by decide)).trans
        ((advance_other _ _ .x6 .x10 _ (by decide) (by decide) (by decide)).trans
          ((advance_other _ _ .x28 .x10 _ (by decide) (by decide) (by decide)).trans
            (advance_written _ _ .x10 _ (by decide))))
    have statusF : f.regs.get? .x11 = s.regs.get? .x11 := by
      unfold f e d c b a
      rw [branch_other _ _ _ _ .x11 (by decide) (by decide)]
      repeat rw [advance_other _ _ _ .x11 _ (by decide) (by decide) (by decide)]
    have addrNext := input_next (payloadAddress layout initial) i
    have nextStep : Discv5.LoadBE.appendByte v (UInt8.ofBitVec byte) = nextValue := rfl
    by_cases done : n = 0
    · subst n
      simp only [BitVec.ofNat_eq_ofNat, ne_eq, not_true_eq_false, if_false] at pcF
      exact ⟨f, run, pcF, statusF, valF⟩
    · have nz : BitVec.ofNat 64 n ≠ 0#64 := by
        intro h
        have t := congrArg BitVec.toNat h
        rw [toNat_ofNat_small n (by have := parsed.2.2; omega)] at t
        exact done t
      rw [if_pos nz] at pcF
      rw [addrNext] at ptrF
      obtain ⟨t, tail, atEnd, statusSame, val⟩ :=
        ih (Nat.pos_of_ne_zero done) (i + 1) (by omega) f nextValue envf pcF countF ptrF valF
      refine ⟨t, ?_, atEnd, statusSame.trans statusF, ?_⟩
      · have joined := run.trans tail
        change Retires base s (_ ++ loopTrace base (addr + 1#64) n) t
        rw [addrNext]
        exact joined
      · simp only [readBytes, List.map_cons, Discv5.LoadBE.accumulate, nextStep]
        rw [addrNext]
        exact val

def trace (layout : Placement) (s : Machine) (base : Address) : List Access :=
  [event base 0, event base 1, event base 2] ++
  if item s = 0#64 then [event base 25] else
  [event base 3 (some (item s, 8)), event base 4, event base 5] ++
  if kind layout s ≠ 1#64 then [event base 25] else
  [event base 6 (some (item s + 16#64, 8)), event base 7, event base 8] ++
  if 8 < (length layout s).toNat then [event base 25] else
  [event base 9 (some (item s + 8#64, 8)), event base 10, event base 11, event base 12, event base 13,
    event base 14, event base 15] ++
  if length layout s = 0#64 then [event base 24, event base 25] else
  [event base 16 (some (payloadAddress layout s, 1)), event base 17] ++
  if (codeView layout s).byteAt (payloadAddress layout s) = 0#8 then [event base 25] else
  loopTrace base (payloadAddress layout s) (length layout s).toNat ++ [event base 24, event base 25]

private theorem return_path {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (env : Kept initial s)
    (pc : s.regs.get? .PC = some (base + 76#64)) :
    ∃ t, Retires base s [event base 25] t ∧ t.regs.get? .PC = some (link initial) ∧
      t.regs.get? .x10 = s.regs.get? .x10 ∧ t.regs.get? .x11 = s.regs.get? .x11 := by
  exact ⟨_, step_return entry env pc, branch_pc _ _ _ true,
    branch_other _ _ _ _ .x10 (by decide) (by decide),
    branch_other _ _ _ _ .x11 (by decide) (by decide)⟩

private theorem success_path {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (env : Kept initial s)
    (pc : s.regs.get? .PC = some (base + 74#64)) :
    ∃ t, Retires base s [event base 24, event base 25] t ∧ t.regs.get? .PC = some (link initial) ∧
      t.regs.get? .x10 = s.regs.get? .x10 ∧ t.regs.get? .x11 = some (1#64) := by
  have ok := step_success entry env pc
  obtain ⟨t, ret, dest, val, st⟩ := return_path entry (env.trans ok.keeps) (advance_pc _ _ _ _)
  exact ⟨t, ok.trans ret, dest, val.trans (advance_other _ _ .x11 .x10 _ (by decide) (by decide) (by decide)),
    st.trans (advance_written _ _ .x11 _ (by decide))⟩

private theorem first_path {layout : Placement} {initial : Machine} {base : Address}
    (entry : Entry layout initial base) :
    ∃ s, Retires base initial [event base 0, event base 1, event base 2] s ∧
      s.regs.get? .PC = some (if item initial = 0#64 then base + 76#64 else base + 6#64) ∧
      s.regs.get? .x12 = some (item initial) ∧
      s.regs.get? .x11 = some (0#64) ∧ s.regs.get? .x10 = some (scratch initial) := by
  let a := advance initial (base + 2#64) .x12 (item initial)
  have pc : initial.regs.get? .PC = some (base + 0#64) := by rw [BitVec.add_zero]; exact entry.pc
  have ra := step_take_item entry (.refl _) (item initial) pc entry.itemValue
  let b := advance a (base + 4#64) .x11 (0#64)
  have rb := step_clear_status entry ra.keeps (advance_pc _ _ _ _)
  have itemB : b.regs.get? .x12 = some (item initial) := by
    dsimp only [b, a]
    simp (discharger := decide) only [advance_other, advance_written]
  have rc := step_missing entry (ra.trans rb).keeps _ (advance_pc _ _ _ _) itemB
  refine ⟨_, ra.trans (rb.trans rc), ?_, ?_, ?_, ?_⟩
  · simpa only [decide_eq_true_eq] using
      (branch_pc b (base + 6#64) (base + 76#64) (decide (item initial = 0#64)))
  · rw [branch_other _ _ _ _ .x12 (by decide) (by decide)]
    exact itemB
  · rw [branch_other _ _ _ _ .x11 (by decide) (by decide)]
    exact advance_written _ _ .x11 _ (by decide)
  · rw [branch_other _ _ _ _ .x10 (by decide) (by decide)]
    simp (discharger := decide) only [advance_other]
    exact entry.scratchValue

private theorem kind_path {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (env : Kept initial s)
    (pc : s.regs.get? .PC = some (base + 6#64)) (ptr : s.regs.get? .x12 = some (item initial))
    (live : item initial ≠ 0#64) :
    ∃ t, Retires base s [event base 3 (some (item initial, 8)), event base 4, event base 5] t ∧
      t.regs.get? .PC = some (if kind layout initial ≠ 1#64 then base + 76#64 else base + 16#64) ∧
      t.regs.get? .x12 = some (item initial) ∧ t.regs.get? .x11 = s.regs.get? .x11 ∧
      t.regs.get? .x10 = s.regs.get? .x10 := by
  let a := advance s (base + 10#64) .x5 (kind layout initial)
  have ra := step_load_kind entry env pc ptr live
  let b := advance a (base + 12#64) .x17 (1#64)
  have rb := step_kind_tag entry (env.trans ra.keeps) (advance_pc _ _ _ _)
  have value : b.regs.get? .x5 = some (kind layout initial) := by
    dsimp only [b, a]
    simp (discharger := decide) only [advance_other, advance_written]
  have rc := step_kind_reject entry (env.trans (ra.trans rb).keeps) _ _
    (advance_pc _ _ _ _) value (advance_written _ _ .x17 _ (by decide))
  refine ⟨_, ra.trans (rb.trans rc), ?_, ?_, ?_, ?_⟩
  · simpa only [decide_eq_true_eq] using
      (branch_pc b (base + 16#64) (base + 76#64) (decide (kind layout initial ≠ 1#64)))
  · dsimp only [b, a]
    simpa (discharger := decide) only [branch_other, advance_other] using ptr
  · dsimp only [b, a]
    simp (discharger := decide) only [branch_other, advance_other]
  · dsimp only [b, a]
    simp (discharger := decide) only [branch_other, advance_other]

private theorem length_path {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (env : Kept initial s)
    (pc : s.regs.get? .PC = some (base + 16#64)) (ptr : s.regs.get? .x12 = some (item initial))
    (live : item initial ≠ 0#64) (bytes : kind layout initial = 1#64) :
    ∃ t, Retires base s [event base 6 (some (item initial + 16#64, 8)), event base 7, event base 8] t ∧
      t.regs.get? .PC = some (if 8 < (length layout initial).toNat then base + 76#64 else base + 26#64) ∧
      t.regs.get? .x12 = some (item initial) ∧ t.regs.get? .x6 = some (length layout initial) ∧
      t.regs.get? .x11 = s.regs.get? .x11 ∧ t.regs.get? .x10 = s.regs.get? .x10 := by
  let a := advance s (base + 20#64) .x6 (length layout initial)
  have ra := step_load_length entry env pc ptr live bytes
  let b := advance a (base + 22#64) .x17 (8#64)
  have rb := step_limit entry (env.trans ra.keeps) (advance_pc _ _ _ _)
  have value : b.regs.get? .x6 = some (length layout initial) := by
    dsimp only [b, a]
    simp (discharger := decide) only [advance_other, advance_written]
  have rc := step_size_reject entry (env.trans (ra.trans rb).keeps) (8#64) _
    (advance_pc _ _ _ _) (advance_written _ _ .x17 _ (by decide)) value
  refine ⟨_, ra.trans (rb.trans rc), ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [decide_eq_true_eq] using
      (branch_pc b (base + 26#64) (base + 76#64) (decide (8 < (length layout initial).toNat)))
  · dsimp only [b, a]
    simpa (discharger := decide) only [branch_other, advance_other] using ptr
  · simpa (discharger := decide) only [branch_other] using value
  · dsimp only [b, a]
    simp (discharger := decide) only [branch_other, advance_other]
  · dsimp only [b, a]
    simp (discharger := decide) only [branch_other, advance_other]

private theorem accepted_path {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (env : Kept initial s)
    (pc : s.regs.get? .PC = some (base + 26#64)) (ptr : s.regs.get? .x12 = some (item initial))
    (count : s.regs.get? .x6 = some (length layout initial))
    (value : s.regs.get? .x10 = some (scratch initial)) (parsed : parsedBytes layout initial) :
    ∃ t, Retires base s [event base 9 (some (item initial + 8#64, 8)), event base 10, event base 11,
        event base 12, event base 13, event base 14, event base 15] t ∧
      t.regs.get? .PC = some (if length layout initial = 0#64 then base + 74#64 else base + 48#64) ∧
      t.regs.get? .x28 = some (payloadAddress layout initial) ∧
      t.regs.get? .x6 = some (length layout initial) ∧
      t.regs.get? .x11 = s.regs.get? .x11 ∧ t.regs.get? .x10 = some (0#64) := by
  let a := advance s (base + 30#64) .x7 (payloadOffset layout initial)
  have ra := step_load_offset entry env pc ptr parsed
  let b := advance a (base + 32#64) .x17 (8192#64)
  have rb := step_upper entry (env.trans ra.keeps) (advance_pc _ _ _ _)
  let c := advance b (base + 36#64) .x17 (9408#64)
  have rc := step_lower entry (env.trans (ra.trans rb).keeps) (8192#64)
    (advance_pc _ _ _ _) (advance_written _ _ .x17 _ (by decide))
  let d := advance c (base + 40#64) .x28 (scratch initial + 9408#64)
  have vc : c.regs.get? .x10 = some (scratch initial) := by
    dsimp only [c, b, a]
    simpa (discharger := decide) only [advance_other] using value
  have rd := step_scratch_add entry (env.trans (ra.trans (rb.trans rc)).keeps) _ _
    (advance_pc _ _ _ _) vc (advance_written _ _ .x17 _ (by decide))
  let e := advance d (base + 42#64) .x28 (payloadAddress layout initial)
  have offsetD : d.regs.get? .x7 = some (payloadOffset layout initial) := by
    dsimp only [d, c, b, a]
    simp (discharger := decide) only [advance_other, advance_written]
  have re := step_payload_add entry (env.trans (ra.trans (rb.trans (rc.trans rd))).keeps) _ _
    (advance_pc _ _ _ _) (advance_written _ _ .x28 _ (by decide)) offsetD
  let f := advance e (base + 44#64) .x10 (0#64)
  have rf := step_clear_value entry (env.trans (ra.trans (rb.trans (rc.trans (rd.trans re)))).keeps)
    (advance_pc _ _ _ _)
  have countF : f.regs.get? .x6 = some (length layout initial) := by
    dsimp only [f, e, d, c, b, a]
    simpa (discharger := decide) only [advance_other] using count
  have rg := step_empty entry (env.trans (ra.trans (rb.trans (rc.trans (rd.trans (re.trans rf))))).keeps) _
    (advance_pc _ _ _ _) countF
  refine ⟨_, ra.trans (rb.trans (rc.trans (rd.trans (re.trans (rf.trans rg))))), ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [decide_eq_true_eq] using
      (branch_pc f (base + 48#64) (base + 74#64) (decide (length layout initial = 0#64)))
  · dsimp only [f, e]
    simp (discharger := decide) only [branch_other, advance_other, advance_written]
    rfl
  · simpa (discharger := decide) only [branch_other] using countF
  · dsimp only [f, e, d, c, b, a]
    simp (discharger := decide) only [branch_other, advance_other]
  · dsimp only [f]
    simp (discharger := decide) only [branch_other, advance_written]

private theorem leading_path {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (env : Kept initial s)
    (pc : s.regs.get? .PC = some (base + 48#64))
    (ptr : s.regs.get? .x28 = some (payloadAddress layout initial))
    (parsed : parsedBytes layout initial) (positive : 0 < (length layout initial).toNat) :
    ∃ t, Retires base s [event base 16 (some (payloadAddress layout initial, 1)), event base 17] t ∧
      t.regs.get? .PC = some (if (codeView layout initial).byteAt (payloadAddress layout initial) = 0#8
        then base + 76#64 else base + 56#64) ∧
      t.regs.get? .x28 = s.regs.get? .x28 ∧ t.regs.get? .x6 = s.regs.get? .x6 ∧
      t.regs.get? .x11 = s.regs.get? .x11 ∧ t.regs.get? .x10 = s.regs.get? .x10 := by
  let addr := payloadAddress layout initial
  let byte := (codeView layout initial).byteAt addr
  let low := byte.zeroExtend 64
  let a := advance s (base + 52#64) .x29 low
  have grant : DataGranted layout initial addr 1 := by
    simpa only [BitVec.add_zero] using (DataGranted.payload parsed 0 positive)
  have ra := step_load_byte entry env addr pc ptr grant
  have rb := step_zero_byte entry (env.trans ra.keeps) low (advance_pc _ _ _ _)
    (advance_written _ _ .x29 _ (by decide))
  refine ⟨_, ra.trans rb, ?_, ?_, ?_, ?_, ?_⟩
  · have hb := branch_pc a (base + 56#64) (base + 76#64) (decide (low = 0#64))
    change _ = some (if byte = 0#8 then base + 76#64 else base + 56#64)
    by_cases zero : byte = 0#8
    · have hz : low = 0#64 := by unfold low; rw [zero]; rfl
      simpa only [decide_eq_true_eq, zero, hz, if_true] using hb
    · have hn : low ≠ 0#64 := zero_extend_nonzero _ zero
      simpa only [decide_eq_true_eq, if_neg zero, if_neg hn] using hb
  all_goals
    dsimp only [a]
    simp (discharger := decide) only [branch_other, advance_other]

set_option maxHeartbeats 4000000 in
theorem replay {layout : Placement} {initial : Machine} {base : Address}
    (entry : Entry layout initial base) :
    ∃ t, Retires base initial (trace layout initial base) t ∧
      t.regs.get? .PC = some (link initial) ∧ t.regs.get? .x10 = some (returnedValue layout initial) ∧
      t.regs.get? .x11 = some (returnedStatus layout initial) := by
  obtain ⟨a, ra, pa, ia, sa, va⟩ := first_path entry
  by_cases missing : item initial = 0#64
  · obtain ⟨t, ret, pt, vt, st⟩ := return_path entry ra.keeps (by rwa [if_pos missing] at pa)
    refine ⟨t, ?_, pt, ?_, ?_⟩
    · simpa only [trace, if_pos missing] using ra.trans ret
    · simpa [returnedValue, missing] using vt.trans va
    · simpa [returnedStatus, result, missing, reference] using st.trans sa
  rw [if_neg missing] at pa
  obtain ⟨b, rb, pb, ib, sb, vb⟩ := kind_path entry ra.keeps pa ia missing
  by_cases wrong : kind layout initial ≠ 1#64
  · obtain ⟨t, ret, pt, vt, st⟩ := return_path entry (ra.trans rb).keeps (by rwa [if_pos wrong] at pb)
    refine ⟨t, ?_, pt, ?_, ?_⟩
    · simpa only [trace, if_neg missing, if_pos wrong] using ra.trans (rb.trans ret)
    · simpa [returnedValue, wrong] using vt.trans (vb.trans va)
    · simpa [returnedStatus, result, missing, reference, wrong] using st.trans (sb.trans sa)
  have bytes : kind layout initial = 1#64 := Classical.not_not.mp wrong
  rw [if_neg wrong] at pb
  obtain ⟨c, rc, pc, ic, nc, sc, vc⟩ := length_path entry (ra.trans rb).keeps pb ib missing bytes
  by_cases oversized : 8 < (length layout initial).toNat
  · obtain ⟨t, ret, pt, vt, st⟩ :=
      return_path entry (ra.trans (rb.trans rc)).keeps (by rwa [if_pos oversized] at pc)
    refine ⟨t, ?_, pt, ?_, ?_⟩
    · simpa only [trace, if_neg missing, if_neg wrong, if_pos oversized] using ra.trans (rb.trans (rc.trans ret))
    · simpa [returnedValue, oversized] using vt.trans (vc.trans (vb.trans va))
    · simpa [returnedStatus, result, missing, reference, oversized] using st.trans (sc.trans (sb.trans sa))
  rw [if_neg oversized] at pc
  have parsed : parsedBytes layout initial := ⟨missing, bytes, Nat.le_of_not_gt oversized⟩
  obtain ⟨d, rd, pd, dd, nd, sd, vd⟩ :=
    accepted_path entry (ra.trans (rb.trans rc)).keeps pc ic nc (vc.trans (vb.trans va)) parsed
  by_cases empty : length layout initial = 0#64
  · obtain ⟨t, ret, pt, vt, st⟩ :=
      success_path entry (ra.trans (rb.trans (rc.trans rd))).keeps (by rwa [if_pos empty] at pd)
    refine ⟨t, ?_, pt, ?_, ?_⟩
    · simpa only [trace, if_neg missing, if_neg wrong, if_neg oversized, if_pos empty] using
        ra.trans (rb.trans (rc.trans (rd.trans ret)))
    · simpa [returnedValue, result, reference, missing, bytes, oversized, empty] using vt.trans vd
    · simpa [returnedStatus, result, reference, missing, bytes, oversized, empty] using st
  rw [if_neg empty] at pd
  have positive : 0 < (length layout initial).toNat := by
    apply Nat.pos_of_ne_zero
    intro zero
    exact empty (BitVec.eq_of_toNat_eq zero)
  obtain ⟨e, re, pe, de, ne, se, ve⟩ := leading_path entry (ra.trans (rb.trans (rc.trans rd))).keeps pd dd parsed positive
  let addr := payloadAddress layout initial
  let byte := (codeView layout initial).byteAt addr
  cases count : (length layout initial).toNat with
  | zero => rw [count] at positive; omega
  | succ n =>
    have payloadShape : payload layout initial = byte :: readBytes (codeView layout initial) (addr + 1#64) n := by
      show readBytes (codeView layout initial) addr (length layout initial).toNat = _
      rw [count]
      rfl
    by_cases leadingZero : (codeView layout initial).byteAt (payloadAddress layout initial) = 0#8
    · obtain ⟨t, ret, pt, vt, st⟩ :=
        return_path entry (ra.trans (rb.trans (rc.trans (rd.trans re)))).keeps (by rwa [if_pos leadingZero] at pe)
      refine ⟨t, ?_, pt, ?_, ?_⟩
      · simpa only [trace, if_neg missing, if_neg wrong, if_neg oversized, if_neg empty, if_pos leadingZero] using
          ra.trans (rb.trans (rc.trans (rd.trans (re.trans ret))))
      · simpa [returnedValue, result, reference, missing, bytes, oversized, empty, payloadShape, byte, addr, leadingZero] using
          vt.trans (ve.trans vd)
      · simpa [returnedStatus, result, reference, missing, bytes, oversized, empty, payloadShape, byte, addr, leadingZero] using
          st.trans (se.trans (sd.trans (sc.trans (sb.trans sa))))
    · rw [if_neg leadingZero] at pe
      have countReg : e.regs.get? .x6 = some (BitVec.ofNat 64 (length layout initial).toNat) := by
        rw [BitVec.ofNat_toNat]
        exact ne.trans nd
      have ptrReg : e.regs.get? .x28 = some (addr + BitVec.ofNat 64 0) := by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact de.trans dd
      obtain ⟨f, rf, pf, _, vf⟩ := loop entry parsed (length layout initial).toNat positive 0 (by omega)
        e (0#64) (ra.trans (rb.trans (rc.trans (rd.trans re)))).keeps pe countReg ptrReg (ve.trans vd)
      have rf' : Retires base e (loopTrace base addr (length layout initial).toNat) f := by
        simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using rf
      obtain ⟨t, ret, pt, vt, st⟩ :=
        success_path entry (ra.trans (rb.trans (rc.trans (rd.trans (re.trans rf'))))).keeps pf
      have valueMatches : Discv5.LoadBE.accumulate 0 ((payload layout initial).map UInt8.ofBitVec) =
          BitVec.ofNat 64 (Discv5.LoadBE.reference ((payload layout initial).map UInt8.ofBitVec)) := by
        apply BitVec.eq_of_toNat_eq
        have small : ((payload layout initial).map UInt8.ofBitVec).length ≤ 8 := by
          rw [List.length_map, readBytes_length]
          exact parsed.2.2
        rw [Discv5.LoadBE.accumulate_matches_reference _ small, BitVec.toNat_ofNat]
        exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Discv5.LoadBE.reference_lt _)
          (Nat.le_trans (Nat.pow_le_pow_right (by decide) small) (by decide)))).symm
      refine ⟨t, ?_, pt, ?_, ?_⟩
      · simpa only [trace, if_neg missing, if_neg wrong, if_neg oversized, if_neg empty, if_neg leadingZero, List.append_assoc] using
          ra.trans (rb.trans (rc.trans (rd.trans (re.trans (rf'.trans ret)))))
      · have val : t.regs.get? .x10 = some (Discv5.LoadBE.accumulate 0 ((payload layout initial).map UInt8.ofBitVec)) := by
          simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using vt.trans vf
        rw [valueMatches] at val
        simpa [returnedValue, result, reference, missing, bytes, oversized, empty, payloadShape, byte, addr, leadingZero] using val
      · simpa [returnedStatus, result, reference, missing, bytes, oversized, empty, payloadShape, byte, addr, leadingZero] using st

end Discv5.ItemUInt.RISCV64
