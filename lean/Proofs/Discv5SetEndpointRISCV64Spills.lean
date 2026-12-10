import Proofs.Discv5SetEndpointRISCV64Prologue

namespace Discv5.SetEndpoint.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view patchWord savedGpr run_store_word patch_word_outside add_immediate word_regs saved_put saved_values_equal)
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.StoreBE.RISCV64 (patchRAM)

private theorem saved_word_unchanged (s : Machine) (addr value : Address) (i : Nat) :
    savedGpr (patchWord s addr value) i = savedGpr s i := by
  have same := word_regs s addr value
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
    simp only [savedGpr, same]
  | _ + 13 => rfl

theorem saved_values_equal (p : Placement) (s : Machine) (base : Address) (n i : Nat) :
    savedGpr (pushState p s base n) i = savedGpr s i := by
  induction n with
  | zero => simp only [pushState, allocation, saved_put .PC _ _ (.inl rfl),
      saved_put .x2 _ _ (.inr (.inr rfl)), saved_put .nextPC _ _ (.inr (.inl rfl))]
  | succ n ih => simp only [pushState, saved_put .PC _ _ (.inl rfl),
      saved_word_unchanged, saved_put .nextPC _ _ (.inr (.inl rfl)), ih]

def SavedPresent (s : Machine) : Prop := ∀ i < 13, ∃ value, savedGpr s i = some value

private theorem present_after_put (s : Machine) (r q : Register) (v : RegisterType r)
    (present : ∃ value, s.regs.get? q = some value) :
    ∃ value, (put s r v).regs.get? q = some value := by
  by_cases same : q = r
  · subst q
    exact ⟨v,read_put _ _ _⟩
  · obtain ⟨value,known⟩ := present
    exact ⟨value,(read_put_other _ _ _ _ same).trans known⟩

theorem SavedPresent.put {s : Machine} (h : SavedPresent s) (r : Register) (v : RegisterType r) :
    SavedPresent (put s r v) := by
  intro i fit
  have initial := h i fit
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [savedGpr] at initial ⊢ <;>
    first
    | exact present_after_put s r .x1 v initial
    | exact present_after_put s r .x8 v initial
    | exact present_after_put s r .x9 v initial
    | exact present_after_put s r .x18 v initial
    | exact present_after_put s r .x19 v initial
    | exact present_after_put s r .x20 v initial
    | exact present_after_put s r .x21 v initial
    | exact present_after_put s r .x22 v initial
    | exact present_after_put s r .x23 v initial
    | exact present_after_put s r .x24 v initial
    | exact present_after_put s r .x25 v initial
    | exact present_after_put s r .x26 v initial
    | exact present_after_put s r .x27 v initial

theorem push_saved_present {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (n : Nat) : SavedPresent (pushState p s base n) := by
  intro i fit
  obtain ⟨value,known⟩ := entry.saved i fit
  exact ⟨value,(saved_values_equal p s base n i).trans known⟩


theorem push_pc (place : Placement) (s : Machine) (base : Address) (n : Nat) :
    (pushState place s base n).regs.get? .PC = some (slotPC base n) := by
  cases n <;> exact read_put _ _ _

theorem push_sp (place : Placement) (s : Machine) (base : Address) (n : Nat) :
    (pushState place s base n).regs.get? .x2 = some (localStack s).base := by
  induction n with
  | zero =>
    unfold pushState allocation
    rw [read_put_other _ _ _ _ (by decide), read_put]
  | succ n ih =>
    unfold pushState
    rw [read_put_other _ _ _ _ (by decide), word_regs, read_put_other _ _ _ _ (by decide)]
    exact ih


private theorem word_mem (s t : Machine) (addr value : Address) (same : s.mem = t.mem) :
    (patchWord s addr value).mem = (patchWord t addr value).mem := by
  unfold patchWord
  generalize List.range 8 = indices
  induction indices generalizing s t with
  | nil => exact same
  | cons i rest ih =>
    apply ih _ _
    change s.mem.insert _ _ = t.mem.insert _ _
    rw [same]

theorem push_mem (place : Placement) (s : Machine) (base : Address) (n : Nat) :
    (pushState place s base n).mem = (spillMemory place s n).mem := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (patchWord (put (pushState place s base n) .nextPC _) _ _).mem =
      (patchWord (spillMemory place s n) _ _).mem
    exact word_mem _ _ _ _ ih


theorem push_preserves_readable {place : Placement} {s : Machine} {base a : Address}
    (entry : Entry place s base) (readable : Readable s base a) (away : ¬(stack s).Contains a)
    (n : Nat) (fit : n ≤ 13) :
    (view place (pushState place s base n)).byteAt a = (view place s).byteAt a := by
  have same := push_mem place s base n
  change ((pushState place s base n).mem[(place.physical a).toNat]?).getD 0 = _
  rw [same]
  exact spill_preserves_readable entry readable away n fit

private theorem run_saved_reg (s : Machine) (i : Nat) (fit : i < 13) (v : Address)
    (known : savedGpr s i = some v) :
    (rX_bits (.Regidx (saveIndex i))).run s = .ok v s := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [savedGpr] at known <;>
    simp [saveIndex, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg]
  · exact run_read s .x1 v known
  · exact run_read s .x8 v known
  · exact run_read s .x9 v known
  · exact run_read s .x18 v known
  · exact run_read s .x19 v known
  · exact run_read s .x20 v known
  · exact run_read s .x21 v known
  · exact run_read s .x22 v known
  · exact run_read s .x23 v known
  · exact run_read s .x24 v known
  · exact run_read s .x25 v known
  · exact run_read s .x26 v known
  · exact run_read s .x27 v known

theorem snapshot_ready {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (current : Machine) (i : Nat) (fit : i < 13)
    (agrees : savedGpr current i = savedGpr s i) :
    (rX_bits (.Regidx (saveIndex i))).run current = .ok (snapshot s i) current := by
  obtain ⟨value, known⟩ := entry.saved i fit
  have valueEq : snapshot s i = value := by change (savedGpr s i).getD 0 = value; rw [known]; rfl
  rw [valueEq]
  exact run_saved_reg current i fit value (agrees.trans known)

theorem spill_opcode (i : Nat) (fit : i < 13) :
    ∀ j : SiteIndex, j.val = i + 1 →
      (siteAt j).offset = 2 + 2 * i ∧ (siteAt j).encoding.width = 2 ∧
      (siteAt j).scalar = .STORE (BitVec.ofNat 12 (8 * i), .Regidx (saveIndex i), .Regidx 2, 8) := by
  intro j index
  have same : j = (⟨i + 1, by omega⟩ : SiteIndex) := Fin.ext index
  rw [same]
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, rfl, rfl⟩

theorem spill_one {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (n : Nat) (fit : n < 13) :
    let index : SiteIndex := ⟨n + 1, by omega⟩
    Replay p base (link s) (pushState p s base n)
      [.caller (observe (pushState p s base n) (sitePC base index) (siteAt index))] (pushState p s base (n + 1)) := by
  intro index
  let here := pushState p s base n
  let advanced := put here .nextPC (slotPC base (n + 1))
  have ⟨offset, width, op⟩ := spill_opcode n fit index rfl
  have sitePC : base + BitVec.ofNat 64 (siteAt index).offset = slotPC base n := by
    rw [offset]
    rfl
  have pc : here.regs.get? .PC = some (base + BitVec.ofNat 64 (siteAt index).offset) := by
    rw [sitePC]
    exact push_pc p s base n
  have next : slotPC base n + 2#64 = slotPC base (n + 1) := by
    change base + BitVec.ofNat 64 (2 + 2 * n) + 2#64 = base + BitVec.ofNat 64 (2 + 2 * (n + 1))
    rw [BitVec.add_assoc]
    change base + (BitVec.ofNat 64 (2 + 2 * n) + BitVec.ofNat 64 2) = _
    rw [← BitVec.ofNat_add, show 2 + 2 * n + 2 = 2 + 2 * (n + 1) by omega]
  have advancedFrame : Frame p s advanced :=
    (prologue_frame entry n (by omega)).put .nextPC _ (by decide)
  have pointer : advanced.regs.get? .x2 = some (localStack s).base := by
    change (put here .nextPC _).regs.get? .x2 = _
    rw [read_put_other _ _ _ _ (by decide)]
    exact push_sp p s base n
  have snapshotRead : (rX_bits (.Regidx (saveIndex n))).run advanced = .ok (snapshot s n) advanced := by
    apply snapshot_ready entry advanced n fit
    change savedGpr (put here .nextPC _) n = _
    rw [saved_put .nextPC _ _ (.inr (.inl rfl))]
    exact saved_values_equal p s base n n
  have imm (number : Nat) (small : number < 2048) :
      sign_extend (m := 64) (BitVec.ofNat 12 number) = BitVec.ofNat 64 number := by
    change (BitVec.ofNat 12 number).signExtend 64 = BitVec.ofNat 64 number
    have lb : (BitVec.ofNat 12 number).msb = false := by
      have reduced : (BitVec.ofNat 12 number).toNat = number := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      apply Bool.eq_false_iff.mpr
      intro high
      have ge := BitVec.msb_eq_true_iff_two_mul_ge.mp high
      rw [reduced] at ge
      omega
    rw [BitVec.signExtend_eq_setWidth_of_msb_false lb]
    exact BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)
  obtain ⟨span, aligned⟩ := spill_slot entry n fit
  have wordEffect : (executeScalar (siteAt index).scalar).run advanced =
      .ok (.Retire_Success ()) (patchWord advanced (p.physical (spillSlot s n)) (snapshot s n)) := by
    rw [op]
    apply run_store_word _ _ (entry.platform.writeWord advanced advancedFrame.stable _ (fun i hi => ⟨stack s,by simp [writeRegions],span i hi⟩) aligned) aligned pointer _ snapshotRead
    rw [imm (8 * n) (by omega)]
    rfl
  have effect : (executeScalar (siteAt index).scalar).run
      (put here .nextPC (base + BitVec.ofNat 64 (siteAt index).offset +
        BitVec.ofNat 64 (siteAt index).encoding.width)) =
      .ok (.Retire_Success ()) (patchWord advanced (p.physical (spillSlot s n)) (snapshot s n)) := by
    rw [sitePC, width]
    change (executeScalar (siteAt index).scalar).run (put here .nextPC (slotPC base n + 2#64)) = _
    rw [next]
    exact wordEffect
  have nextPC : (patchWord advanced (p.physical (spillSlot s n)) (snapshot s n)).regs.get? .nextPC =
      some (slotPC base (n + 1)) := by
    rw [word_regs]
    exact read_put _ _ _
  exact retire_at index entry (prologue_frame entry n (by omega)) pc effect nextPC

theorem spills {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (n : Nat) (fit : n ≤ 13) :
    ∃ trace, Replay p base (link s) s trace (pushState p s base n) := by
  induction n with
  | zero => exact ⟨_, allocate_stack entry⟩
  | succ n ih =>
    obtain ⟨trace, run⟩ := ih (by omega)
    exact ⟨_, run.append (spill_one entry n (by omega))⟩


/-- Allocation and the first n saved-register stores retire exactly n+1
instructions. This witness retains the trace length for the fixed bound. -/
theorem spills_count {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (n : Nat) (fits : n ≤ 13) :
    ∃ trace, Replay p base (link s) s trace (pushState p s base n) ∧ trace.length = n + 1 := by
  induction n with
  | zero => exact ⟨_, allocate_stack entry, rfl⟩
  | succ n ih =>
    obtain ⟨trace, run, length⟩ := ih (by omega)
    refine ⟨_, run.append (spill_one entry n (by omega)), ?_⟩
    simp [List.length_append, length]


end Discv5.SetEndpoint.RISCV64
