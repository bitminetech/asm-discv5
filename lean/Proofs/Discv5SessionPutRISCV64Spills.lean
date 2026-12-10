import Proofs.Discv5SessionPutRISCV64Grant

namespace Discv5.SessionPut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.SessionFind.RISCV64 (executeScalar)
open Discv5.Bucket.RISCV64 (Placement patchWord word_regs savedGpr saved_put saveIndex snapshot)

def spillIndex (n : Nat) : Nat := if n < 9 then n else n + 2

def spillAddress (s : Machine) (n : Nat) : Address :=
  (localStack s).base + BitVec.ofNat 64 (8 * spillIndex n)

def spillState (p : Placement) (s : Machine) (base : Address) : Nat → Machine
  | 0 => allocation s base
  | n + 1 =>
    let current := spillState p s base n
    let next := base + BitVec.ofNat 64 (4 + 2 * n)
    put (patchWord (put current .nextPC next) (p.physical (spillAddress s n))
      (snapshot s (spillIndex n))) .PC next

theorem spill_register {p : Placement} {s : Machine} {base : Address} (n : Nat)
    (r : Register) (fixed : r ≠ .PC ∧ r ≠ .nextPC ∧ r ≠ .x2) :
    (spillState p s base n).regs.get? r = s.regs.get? r := by
  induction n with
  | zero =>
    simp only [spillState, allocation, prepared, read_put_other _ _ _ _ fixed.1,
      read_put_other _ _ _ _ fixed.2.1, read_put_other _ _ _ _ fixed.2.2]
  | succ n ih =>
    simp only [spillState, read_put_other _ _ _ _ fixed.1, word_regs,
      read_put_other _ _ _ _ fixed.2.1, ih]

theorem spill_sp (p : Placement) (s : Machine) (base : Address) (n : Nat) :
    (spillState p s base n).regs.get? .x2 = some (localStack s).base := by
  induction n with
  | zero =>
    simp (config := {decide := true}) only [spillState, allocation, read_put_other, read_put]
  | succ n ih =>
    simp (config := {decide := true}) only [spillState, read_put_other, word_regs, ih]

private theorem spill_slot_fit (n : Nat) (fit : n < 11) : spillIndex n < 13 := by
  unfold spillIndex
  split <;> omega

private theorem saved_read (s : Machine) (i : Nat) (fit : i < 13) {value : Address}
    (known : savedGpr s i = some value) :
    (rX_bits (.Regidx (saveIndex i))).run s = .ok value s := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [savedGpr] at known <;>
    simp [saveIndex, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg]
  all_goals exact run_read _ _ _ known

private theorem spill_saved (p : Placement) (s : Machine) (base : Address) (n i : Nat) :
    savedGpr (spillState p s base n) i = savedGpr s i := by
  induction n with
  | zero =>
    simp only [spillState, allocation, prepared, saved_put .PC _ _ (.inl rfl),
      saved_put .nextPC _ _ (.inr (.inl rfl)), saved_put .x2 _ _ (.inr (.inr rfl))]
  | succ n ih =>
    rw [spillState, saved_put .PC _ _ (.inl rfl)]
    have unchanged (current : Machine) (a b : Address) :
        savedGpr (patchWord current a b) i = savedGpr current i := by
      unfold savedGpr
      rw [word_regs]
    rw [unchanged, saved_put .nextPC _ _ (.inr (.inl rfl)), ih]

private theorem spill_site (n : Nat) (fits : n < 11) :
    let i : Index := ⟨n + 1, by omega⟩
    (siteAt i).offset = 2 + 2 * n ∧ (siteAt i).encoding.width = 2 ∧
    (siteAt i).scalar =
      .STORE (BitVec.ofNat 12 (8 * spillIndex n), .Regidx (saveIndex (spillIndex n)), .Regidx 2, 8) := by
  intro i
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨
      n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, rfl, rfl⟩

private theorem spill_site_pc (base : Address) (n : Nat) (fits : n ≤ 11) :
    sitePC base ⟨n + 1, by omega⟩ = base + BitVec.ofNat 64 (2 + 2 * n) := by
  by_cases last : n = 11
  · subst n
    rfl
  · exact congrArg (fun offset => base + BitVec.ofNat 64 offset) (spill_site n (by omega)).1

private theorem spill_frame {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (n : Nat) (fits : n ≤ 11) : ObserveFrame p s (spillState p s base n) := by
  induction n with
  | zero => exact (allocate_stack entry).2.frame
  | succ n ih =>
    obtain ⟨span, aligned⟩ := local_word entry (show spillIndex n < 14 by
      have := spill_slot_fit n (by omega); omega)
    exact (((ih (by omega)).put .nextPC _ (by decide)).patch entry
      (fun i hi => .inr (localStack_inside entry (span i hi))) aligned).put .PC _ (by decide)

theorem spill_cursor {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (n : Nat) (fits : n ≤ 11) : Cursor p s base ⟨n + 1, by omega⟩ (spillState p s base n) := by
  refine ⟨spill_frame entry n fits, ?_⟩
  cases n with
  | zero => exact (allocate_stack entry).2.pc
  | succ n =>
    rw [spillState, read_put, spill_site_pc base (n + 1) fits]
    rw [show 2 + 2 * (n + 1) = 4 + 2 * n by omega]

private theorem spill_imm (i : Nat) (fit : i < 13) :
    (BitVec.ofNat 12 (8 * i)).signExtend 64 = BitVec.ofNat 64 (8 * i) := by
  have lo : (BitVec.ofNat 12 (8 * i)).msb = false := by
    apply BitVec.msb_eq_false_iff_two_mul_lt.mpr
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false lo]
  exact BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)

set_option maxHeartbeats 600000 in
theorem spill_step {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (n : Nat) (fit : n < 11) :
    let i : Index := ⟨n + 1, by omega⟩
    let current := spillState p s base n
    PatchSegment p s base current [observed current (sitePC base i) (siteAt i)]
      (spillState p s base (n + 1)) := by
  intro i current
  let j : Index := ⟨n + 2, by omega⟩
  let u := prepared base i current
  let k := spillIndex n
  have fits := spill_slot_fit n fit
  obtain ⟨offset, width, op⟩ := spill_site n fit
  have c : Cursor p s base i current := spill_cursor entry n (by omega)
  have next : fall base i = sitePC base j := by
    unfold fall
    rw [width, spill_site_pc base n (by omega)]
    change base + BitVec.ofNat 64 (2 + 2 * n) + 2#64 = sitePC base ⟨(n + 1) + 1, _⟩
    rw [spill_site_pc base (n + 1) (by omega), BitVec.add_assoc]
    change base + (BitVec.ofNat 64 (2 + 2 * n) + BitVec.ofNat 64 2) = _
    rw [← BitVec.ofNat_add, show 2 + 2 * n + 2 = 2 + 2 * (n + 1) by omega]
  have ptr : u.regs.get? .x2 = some (localStack s).base :=
    (read_put_other _ _ _ _ (by decide)).trans (spill_sp p s base n)
  have readPtr : (rX_bits (.Regidx 2)).run u = .ok (localStack s).base u := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x2 _ ptr]
  obtain ⟨value, saved⟩ := entry.saved k fits
  have source : (rX_bits (.Regidx (saveIndex k))).run u = .ok (snapshot s k) u := by
    have valueEq : snapshot s k = value := by unfold snapshot; rw [saved]; rfl
    rw [valueEq]
    apply saved_read u k fits
    change savedGpr (put current .nextPC _) k = _
    rw [saved_put .nextPC _ _ (.inr (.inl rfl)), spill_saved]
    exact saved
  obtain ⟨span, aligned⟩ := local_word entry (show k < 14 by omega)
  have writable : SpanOf (Writable p s) (spillAddress s n) 8 :=
    fun q hq => .inr (localStack_inside entry (span q hq))
  let updated := patchWord u (p.physical (spillAddress s n)) (snapshot s k)
  have effect : (executeScalar (siteAt i).scalar).run u = .ok (.Retire_Success ()) updated := by
    rw [op]
    exact store_word _ _ _ (entry.platform.writeWord u c.preparedFrame.1 _ writable aligned) aligned
      readPtr (by rw [spill_imm k fits]; rfl) source
  have atNext : updated.regs.get? .nextPC = some (sitePC base j) := by
    unfold updated u prepared
    rw [word_regs, read_put, next]
  have step := (c.advancePatch entry effect (fun phys value peer => by
    rw [op]
    have addr : (localStack s).base + (BitVec.ofNat 12 (8 * k)).signExtend 64 = spillAddress s n := by
      rw [spill_imm k fits]
      rfl
    have patched := patch_store_word entry c.preparedFrame peer value _ _ _ readPtr
      (addr.symm ▸ writable) (addr.symm ▸ aligned) source
    simpa only [addr] using patched) atNext (c.preparedFrame.patch entry writable aligned)).1
  have atJ : sitePC base j = base + BitVec.ofNat 64 (4 + 2 * n) := by
    change sitePC base ⟨(n + 1) + 1, _⟩ = _
    rw [spill_site_pc base (n + 1) (by omega), show 2 + 2 * (n + 1) = 4 + 2 * n by omega]
  change PatchSegment p s base current _ (put (patchWord (put current .nextPC (fall base i)) _ _) .PC _)
    at step
  rw [next, atJ] at step
  exact step


def spillEvent (s : Machine) (base : Address) (n : Nat) (fit : n < 11) : Access :=
  event base ⟨n + 1, by omega⟩ (spillAddress s n)

theorem spill_granted {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (n : Nat) (fit : n < 11) :
    let i : Index := ⟨n + 1, by omega⟩
    let u := spillState p s base n
    GrantedTrace p s base [observed u (sitePC base i) (siteAt i)] ∧
      observed u (sitePC base i) (siteAt i) = spillEvent s base n fit := by
  intro i u
  have op : (siteAt i).scalar = _ := (spill_site n fit).2.2
  have fits := spill_slot_fit n fit
  obtain ⟨span, _⟩ := local_word entry (show spillIndex n < 14 by omega)
  have address : effectiveAddress u (siteAt i) = spillAddress s n := by
    simp only [effectiveAddress, op]
    change (u.regs.get? .x2).getD 0 + (BitVec.ofNat 12 (8 * spillIndex n)).signExtend 64 = _
    rw [spill_sp p s base n, spill_imm _ fits]
    rfl
  refine ⟨?_, observed_of_address address⟩
  apply grant_write entry i (spillAddress s n) 8
  · simp only [observed, observe, Discv5.SessionFind.RISCV64.observe, op, address] <;> rfl
  · simp only [observed, observe, Discv5.SessionFind.RISCV64.observe, op]
  · exact fun j hj => .inr (localStack_inside entry (span j hj))

def allocateTrace (s : Machine) (base : Address) : (n : Nat) → n ≤ 11 → List Access
  | 0, _ => [event base 0]
  | n + 1, fits => allocateTrace s base n (by omega) ++ [spillEvent s base n (by omega)]

theorem spill_run {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (n : Nat) (fits : n ≤ 11) :
    PatchSegment p s base s (allocateTrace s base n fits) (spillState p s base n) ∧
      (allocateTrace s base n fits).length = n + 1 ∧ GrantedTrace p s base (allocateTrace s base n fits) := by
  induction n with
  | zero => exact ⟨(allocate_stack entry).1, rfl, grant_pure (u := s) entry 0 rfl rfl⟩
  | succ n ih =>
    obtain ⟨run, count, grants⟩ := ih (by omega)
    have step := spill_step entry n (by omega)
    obtain ⟨grant, same⟩ := spill_granted entry n (by omega)
    dsimp only at step
    rw [same] at step grant
    exact ⟨run.append step, by simp [allocateTrace, count], grants.append grant⟩

theorem spill_outside {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (n : Nat) (fits : n ≤ 11) (address : Address)
    (outside : ∀ a, (localStack s).Contains a → p.physical a ≠ address) :
    (spillState p s base n).mem[address.toNat]? = s.mem[address.toNat]? := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have nk := spill_slot_fit n (by omega)
    obtain ⟨span, aligned⟩ := local_word entry (show spillIndex n < 14 by omega)
    have vn : SpanOf (Writable p s) (spillAddress s n) 8 :=
      fun i hi => .inr (localStack_inside entry (span i hi))
    have apart : ∀ i < 8, address ≠ p.physical (spillAddress s n) + BitVec.ofNat 64 i := by
      intro i hi hit
      have actual := entry.platform.contiguous (spillAddress s n) vn aligned i hi
      exact outside _ (span i hi) (actual.trans hit.symm)
    rw [show (spillState p s base (n + 1)).mem =
      (patchWord (put (spillState p s base n) .nextPC (base + BitVec.ofNat 64 (4 + 2 * n)))
        (p.physical (spillAddress s n)) (snapshot s (spillIndex n))).mem from rfl]
    rw [Discv5.Bucket.RISCV64.patch_word_outside apart]
    exact ih (by omega)

end Discv5.SessionPut.RISCV64
