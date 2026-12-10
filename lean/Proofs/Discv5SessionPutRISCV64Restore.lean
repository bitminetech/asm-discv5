import Proofs.Discv5SessionPutRISCV64Payload
import Proofs.Discv5BucketRISCV64Restore

namespace Discv5.SessionPut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view patchWord patch_word_outside savedGpr saved_put saveIndex
  snapshot destination destination_type restoreValue)
open Discv5.SessionFind.RISCV64 (executeScalar volatile)

private theorem spill_fit (i : Nat) (fit : i < 11) : spillIndex i < 13 := by
  unfold spillIndex
  split <;> omega

private theorem spill_distinct {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {i j a b : Nat} (iFit : i < 11) (jFit : j < 11) (aFit : a < 8) (bFit : b < 8) (different : i ≠ j) :
    p.physical (spillAddress s i) + BitVec.ofNat 64 a ≠
      p.physical (spillAddress s j) + BitVec.ofNat 64 b := by
  obtain ⟨ispan, ia⟩ := local_word entry (show spillIndex i < 14 by have := spill_fit i iFit; omega)
  obtain ⟨jspan, ja⟩ := local_word entry (show spillIndex j < 14 by have := spill_fit j jFit; omega)
  have iw : SpanOf (Writable p s) (spillAddress s i) 8 :=
    fun n hn => .inr (localStack_inside entry (ispan n hn))
  have jw : SpanOf (Writable p s) (spillAddress s j) 8 :=
    fun n hn => .inr (localStack_inside entry (jspan n hn))
  rw [← entry.platform.contiguous _ iw ia a aFit, ← entry.platform.contiguous _ jw ja b bFit]
  intro eq
  have same := entry.platform.distinct _ _ (iw a aFit) (jw b bFit) eq
  unfold spillAddress at same
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at same
  have natural := congrArg BitVec.toNat ((BitVec.add_right_inj (localStack s).base).mp same)
  have fi := spill_fit i iFit
  have fj := spill_fit j jFit
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8 * spillIndex i + a < 2^64 by omega),
    Nat.mod_eq_of_lt (show 8 * spillIndex j + b < 2^64 by omega)] at natural
  have sameIndex : spillIndex i = spillIndex j := by omega
  unfold spillIndex at sameIndex
  split at sameIndex <;> split at sameIndex <;> omega

theorem spill_byte {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (n i a : Nat) (fit : n ≤ 11) (hit : i < n) (within : a < 8) :
    (spillState p s base n).mem[(p.physical (spillAddress s i) + BitVec.ofNat 64 a).toNat]? =
      some (scalarByte (snapshot s (spillIndex i)) a) := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (patchWord (put (spillState p s base n) .nextPC _) (p.physical (spillAddress s n))
      (snapshot s (spillIndex n))).mem[_]? = _
    by_cases same : i = n
    · subst i
      exact patch_word_byte _ _ _ a within
    · rw [patch_word_outside (fun b hb => spill_distinct entry (by omega) (by omega) within hb same)]
      exact ih (by omega) (by omega)

theorem spill_value {p : Placement} {s t : Machine} {base : Address} (entry : Entry p s base)
    (localMem : ∀ a, (localStack s).Contains a →
      t.mem[(p.physical a).toNat]? = (spillState p s base 11).mem[(p.physical a).toNat]?)
    (i : Nat) (fit : i < 11) :
    mappedBytes (view p t) (spillAddress s i) 8 = snapshot s (spillIndex i) := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit bitFits
  have bytes : bit / 8 < 8 := by omega
  have inside : bit % 8 < 8 := Nat.mod_lt _ (by decide)
  have split : 8 * (bit / 8) + bit % 8 = bit := by omega
  obtain ⟨span, aligned⟩ := local_word entry (show spillIndex i < 14 by have := spill_fit i fit; omega)
  have writable : SpanOf (Writable p s) (spillAddress s i) 8 := fun n hn =>
    .inr (localStack_inside entry (span n hn))
  have octet := congrArg (fun b : BitVec 8 => b.getLsbD (bit % 8))
    (Discv5.IPLAN.RISCV64.mapped_octet (view p t) (spillAddress s i) (bit / 8) bytes)
  dsimp only at octet
  rw [BitVec.getLsbD_extractLsb'] at octet
  simp only [inside, decide_true, Bool.true_and, split] at octet
  rw [octet]
  change ((t.mem[(p.physical (spillAddress s i + BitVec.ofNat 64 (bit / 8))).toNat]?).getD 0).getLsbD _ = _
  have hit : (localStack s).Contains (spillAddress s i + BitVec.ofNat 64 (bit / 8)) := span _ bytes
  rw [localMem _ hit, entry.platform.contiguous _ writable aligned _ bytes,
    spill_byte entry 11 i _ (by decide) fit bytes]
  simp [scalarByte, BitVec.getLsbD_ushiftRight, inside, split]

private theorem saved_read (s : Machine) (i : Nat) (fit : i < 13) :
    savedGpr s i = (s.regs.get? (destination i)).map (cast (destination_type i)) := by
  have identity (h : Address = Address) (x : Option Address) : x = x.map (cast h) := by cases x <;> rfl
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => exact identity _ _
  | _ + 13 => omega

private theorem restore_saved (s : Machine) (i j : Nat) (value : Address) (fi : i < 13) (fj : j < 13) :
    savedGpr (restoreValue s i value) j = (if j = i then some value else savedGpr s j) := by
  by_cases same : j = i
  · subst j
    rw [if_pos rfl, saved_read _ i fi, restoreValue, read_put]
    simp
  · rw [if_neg same, saved_read _ j fj, saved_read _ j fj, restoreValue, read_put_other]
    have finite : ∀ i j : Fin 13, destination i = destination j → i = j := by decide +kernel
    exact fun eq => same (congrArg Fin.val (finite ⟨j, fj⟩ ⟨i, fi⟩ eq))

private theorem restore_write (s : Machine) (i : Nat) (v : Address) (fit : i < 13) :
    (wX_bits (.Regidx (saveIndex i)) v).run s = .ok () (restoreValue s i v) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
  | _ + 13 => omega

private theorem writable_dest (i : Nat) : volatile (destination i) = true := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | _ + 13 => rfl

private theorem constrained_dest (i : Nat) (r : Register) (held : r = .x2 ∨ r = .x10 ∨ r = .nextPC) :
    destination i ≠ r := by
  rcases held with rfl | rfl | rfl <;>
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => decide
    | _ + 13 => simp [destination]

def restoreState (s start : Machine) (base : Address) : Nat → Machine
  | 0 => start
  | n + 1 =>
    let next := base + BitVec.ofNat 64 (180 + 2 * n)
    put (restoreValue (put (restoreState s start base n) .nextPC next) (spillIndex n)
      (snapshot s (spillIndex n))) .PC next

theorem restored_memory (s start : Machine) (base : Address) (n : Nat) :
    (restoreState s start base n).mem = start.mem := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem restored_same (s start : Machine) (base : Address) (n : Nat) (r : Register)
    (held : r = .x2 ∨ r = .x10) : (restoreState s start base n).regs.get? r = start.regs.get? r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold restoreState restoreValue
    rw [read_put_other _ _ _ _ (by rcases held with rfl | rfl <;> decide),
      read_put_other _ _ _ _ (Ne.symm (constrained_dest _ _ (held.elim Or.inl (fun h => .inr (.inl h))))),
      read_put_other _ _ _ _ (by rcases held with rfl | rfl <;> decide), ih]

theorem restored_saved {p : Placement} {s start : Machine} {base : Address} (entry : Entry p s base)
    (ctx : WriteContext p s base start)
    (n i : Nat) (limit : n ≤ 11) (fit : i < 13)
    (needed : i = 9 ∨ i = 10 ∨ ∃ m < n, i = spillIndex m) :
    savedGpr (restoreState s start base n) i = savedGpr s i := by
  induction n with
  | zero =>
    rcases needed with rfl | rfl | impossible
    · exact ctx.savedPair .x24 (.inl rfl)
    · exact ctx.savedPair .x25 (.inr rfl)
    · obtain ⟨_, no, _⟩ := impossible; omega
  | succ n ih =>
    unfold restoreState
    rw [saved_put .PC _ _ (.inl rfl), restore_saved _ _ _ _ (spill_fit n (by omega)) fit]
    by_cases found : i = spillIndex n
    · rw [if_pos found, ← found]
      obtain ⟨v, known⟩ := entry.saved i fit
      simp [snapshot, known]
    · rw [if_neg found, saved_put .nextPC _ _ (.inr (.inl rfl))]
      apply ih (by omega)
      rcases needed with nine | ten | ⟨m, hm, atM⟩
      · exact .inl nine
      · exact .inr (.inl ten)
      · have notLast : m ≠ n := fun h => found (h ▸ atM)
        exact .inr (.inr ⟨m, by omega, atM⟩)

theorem restored_all {p : Placement} {s start : Machine} {base : Address} (entry : Entry p s base)
    (ctx : WriteContext p s base start) (i : Nat) (fit : i < 13) :
    savedGpr (restoreState s start base 11) i = savedGpr s i := by
  apply restored_saved entry ctx 11 i (by decide) fit
  by_cases early : i < 9
  · exact .inr (.inr ⟨i, by omega, (if_pos early).symm⟩)
  · by_cases tail : 11 ≤ i
    · refine .inr (.inr ⟨i - 2, by omega, ?_⟩)
      unfold spillIndex
      rw [if_neg (by omega)]
      omega
    · exact if h : i = 9 then .inl h else .inr (.inl (by omega))

private theorem restore_site (n : Nat) (fit : n < 11) :
    let i : Index := ⟨58 + n, by omega⟩
    (siteAt i).offset = 178 + 2 * n ∧ (siteAt i).encoding.width = 2 ∧
    (siteAt i).scalar = .LOAD (BitVec.ofNat 12 (8 * spillIndex n), .Regidx 2,
       .Regidx (saveIndex (spillIndex n)), false, 8) := by
  intro i
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨
      n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, rfl, rfl⟩

private theorem restore_site_pc (base : Address) (n : Nat) (fit : n ≤ 11) :
    sitePC base ⟨58 + n, by omega⟩ = base + BitVec.ofNat 64 (178 + 2 * n) := by
  by_cases last : n = 11
  · subst n; rfl
  · exact congrArg (fun offset => base + BitVec.ofNat 64 offset) (restore_site n (by omega)).1

theorem restore_cursor {p : Placement} {s start : Machine} {base : Address}
    (initial : Cursor p s base 58 start) (n : Nat) (fits : n ≤ 11) :
    Cursor p s base ⟨58 + n, by omega⟩ (restoreState s start base n) := by
  induction n with
  | zero => exact initial
  | succ n ih =>
    constructor
    · exact ((((ih (by omega)).frame.put .nextPC _ (by decide)).put
        (destination (spillIndex n)) _ (writable_dest _)).put .PC _ (by decide))
    · rw [restoreState, read_put, restore_site_pc base (n + 1) fits]
      rw [show 178 + 2 * (n + 1) = 180 + 2 * n by omega]

def restoreEvent (s : Machine) (base : Address) (n : Nat) (fit : n < 11) : Access :=
  event base ⟨58 + n, by omega⟩ (spillAddress s n)

theorem restore_one {p : Placement} {s start : Machine} {base : Address} (entry : Entry p s base)
    (initial : Cursor p s base 58 start) (ctx : WriteContext p s base start)
    (n : Nat) (fit : n < 11) :
    let i : Index := ⟨58 + n, by omega⟩
    let u := restoreState s start base n
    PatchSegment p s base u [observed u (sitePC base i) (siteAt i)] (restoreState s start base (n + 1)) ∧
      GrantedTrace p s base [observed u (sitePC base i) (siteAt i)] ∧
        observed u (sitePC base i) (siteAt i) = restoreEvent s base n fit := by
  intro i u
  let j : Index := ⟨58 + (n + 1), by omega⟩
  let c := restore_cursor initial n (by omega)
  let a := prepared base i u
  let k := spillIndex n
  have kval := spill_fit n fit
  obtain ⟨off, width, scalar⟩ := restore_site n fit
  have op : (siteAt i).scalar = _ := scalar
  have sp : a.regs.get? .x2 = some (localStack s).base :=
    (read_put_other _ _ _ _ (by decide)).trans ((restored_same s start base n .x2 (.inl rfl)).trans ctx.stack)
  have pointer : (rX_bits (.Regidx 2)).run a = .ok (localStack s).base a := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read a .x2 _ sp]
  have unextended : (BitVec.ofNat 12 (8 * k)).signExtend 64 = BitVec.ofNat 64 (8 * k) := by
    have lo : (BitVec.ofNat 12 (8 * k)).msb = false := by
      apply BitVec.msb_eq_false_iff_two_mul_lt.mpr
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [BitVec.signExtend_eq_setWidth_of_msb_false lo]
    exact BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)
  obtain ⟨span, align⟩ := local_word entry (show k < 14 by omega)
  have grant : SpanOf (Readable p s) ((localStack s).base + (BitVec.ofNat 12 (8 * k)).signExtend 64) 8 := by
    rw [unextended]
    exact fun x hx => .inr (.inr (localStack_inside entry (span x hx)))
  have aligned : ((localStack s).base + (BitVec.ofNat 12 (8 * k)).signExtend 64).toNat % 8 = 0 := by
    rw [unextended]
    exact align
  have saved := spill_value (t := a) entry (fun addr h => by
    change u.mem[(p.physical addr).toNat]? = _
    rw [restored_memory]
    exact ctx.localMemory addr h) n fit
  have written : (wX_bits (.Regidx (saveIndex k))
      (mappedBytes (view p a) ((localStack s).base + (BitVec.ofNat 12 (8 * k)).signExtend 64) 8)).run a =
        .ok () (restoreValue a k (snapshot s k)) := by
    rw [unextended]
    change (wX_bits (.Regidx (saveIndex k)) (mappedBytes (view p a) (spillAddress s n) 8)).run a = _
    rw [saved]
    exact restore_write a k _ kval
  have step := load_word entry c.preparedFrame (.Regidx 2) (.Regidx (saveIndex k))
    (BitVec.ofNat 12 (8 * k)) pointer grant aligned written
  have future : fall base i = sitePC base j := by
    unfold fall
    rw [width, restore_site_pc base n (by omega), restore_site_pc base (n + 1) (by omega), BitVec.add_assoc]
    change base + (BitVec.ofNat 64 (178 + 2 * n) + BitVec.ofNat 64 2) = _
    rw [← BitVec.ofNat_add, show 178 + 2 * n + 2 = 178 + 2 * (n + 1) by omega]
  have value : (restoreValue a k (snapshot s k)).regs.get? .nextPC = some (sitePC base j) := by
    unfold restoreValue a prepared
    rw [read_put_other _ _ _ _ (Ne.symm (constrained_dest _ _ (.inr (.inr rfl)))), read_put, future]
  have ret := (c.advancePatch entry (by rw [op]; exact step) (fun phys byte peer => by
    rw [op]
    exact patch_load_word entry c.preparedFrame peer byte (.Regidx 2) (.Regidx (saveIndex k))
      (BitVec.ofNat 12 (8 * k)) pointer grant aligned written) value
    (c.preparedFrame.put (destination k) _ (writable_dest k))).1
  have nextOffset : sitePC base j = base + BitVec.ofNat 64 (180 + 2 * n) := by
    rw [restore_site_pc base (n + 1) (by omega), show 178 + 2 * (n + 1) = 180 + 2 * n by omega]
  change PatchSegment p s base u _ (put (restoreValue (put u .nextPC (fall base i)) k (snapshot s k)) .PC _) at ret
  rw [future, nextOffset] at ret
  have actualAddr : effectiveAddress u (siteAt i) = spillAddress s n := by
    simp only [effectiveAddress, op]
    change (u.regs.get? .x2).getD 0 + (BitVec.ofNat 12 (8 * k)).signExtend 64 = _
    rw [(restored_same s start base n .x2 (.inl rfl)).trans ctx.stack, unextended]
    rfl
  refine ⟨ret, ?_, observed_of_address actualAddr⟩
  apply grant_read entry i (spillAddress s n) 8
  · simp only [observed, observe, Discv5.SessionFind.RISCV64.observe, op, actualAddr] <;> rfl
  · simp only [observed, observe, Discv5.SessionFind.RISCV64.observe, op]
  · exact fun j hj => .inr (.inr (localStack_inside entry (span j hj)))

def restoreTrace (s : Machine) (base : Address) : (n : Nat) → n ≤ 11 → List Access
  | 0, _ => []
  | n + 1, fits => restoreTrace s base n (by omega) ++ [restoreEvent s base n (by omega)]

theorem restore_run {p : Placement} {s start : Machine} {base : Address} (entry : Entry p s base)
    (beginning : Cursor p s base 58 start) (ctx : WriteContext p s base start) (n : Nat) (fit : n ≤ 11) :
    ∃ trace, PatchSegment p s base start trace (restoreState s start base n) ∧ trace.length = n ∧ GrantedTrace p s base trace ∧ trace = restoreTrace s base n fit := by
  induction n with
  | zero => exact ⟨[], .done _, rfl, by simp [GrantedTrace], rfl⟩
  | succ n ih =>
    obtain ⟨trace, run, count, grants, traceEq⟩ := ih (by omega)
    obtain ⟨step, grant, eventEq⟩ := restore_one entry beginning ctx n (by omega)
    exact ⟨_, run.append step, by simp [count], grants.append grant, ((congrArg (· ++ [_]) traceEq).trans (congrArg (fun e => _ ++ [e]) eventEq))⟩

end Discv5.SessionPut.RISCV64
