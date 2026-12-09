import Proofs.Discv5EntrySetRISCV64Prologue

namespace Discv5.EntrySet.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view patchWord savedGpr run_store_word patch_word_outside add_immediate word_regs saved_put saved_values_equal push_pc push_sp push_mem)
open Discv5.CandidateFind.RISCV64 (executeScalar)
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.StoreBE.RISCV64 (patchRAM)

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
    Replay base (link s) (pushState p s base n)
      [observe (pushState p s base n) (sitePC base index) (siteAt index)] (pushState p s base (n + 1)) := by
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
  have pointer : advanced.regs.get? .x2 = some (stack s).base := by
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
    ∃ trace, Replay base (link s) s trace (pushState p s base n) := by
  induction n with
  | zero => exact ⟨_, allocate_stack entry⟩
  | succ n ih =>
    obtain ⟨trace, run⟩ := ih (by omega)
    exact ⟨_, run.append (spill_one entry n (by omega))⟩


/-- Allocation and the first n saved-register stores retire exactly n+1
instructions. This witness retains the trace length for the fixed bound. -/
theorem spills_count {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (n : Nat) (fits : n ≤ 13) :
    ∃ trace, Replay base (link s) s trace (pushState p s base n) ∧ trace.length = n + 1 := by
  induction n with
  | zero => exact ⟨_, allocate_stack entry, rfl⟩
  | succ n ih =>
    obtain ⟨trace, run, length⟩ := ih (by omega)
    refine ⟨_, run.append (spill_one entry n (by omega)), ?_⟩
    simp [List.length_append, length]


end Discv5.EntrySet.RISCV64
