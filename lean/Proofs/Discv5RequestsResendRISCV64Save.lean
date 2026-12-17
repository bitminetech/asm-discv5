import Proofs.Discv5RequestsResendRISCV64Fetch
import Proofs.Discv5BucketRISCV64Spills

noncomputable section

namespace Discv5.RequestsResend.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeFind.RISCV64 (executeScalar)
open Discv5.StoreBE.RISCV64 (patchRAM)
open Discv5.Bucket.RISCV64 (Kept patchWord patch_word_frame patch_word_outside
  word_regs pushState slotPC slotAddress snapshot saveIndex run_store_word allocation
  saved_put saved_values_equal push_pc push_sp add_immediate)

set_option maxRecDepth 10000

theorem save_frame_patch {p : Placement} {s t : Machine} {base addr data : Address}
    (entry : SaveEntry p s base) (frame : Frame p s t) (span : Span (stack s) addr 8)
    (aligned : addr.toNat % 8 = 0) : Frame p s (patchWord t (p.physical addr) data) := by
  have back (i : Nat) (hi : i < 8) := entry.contiguous addr span aligned i hi
  have ram := patch_word_frame (s := t) (physical := p.physical addr) (value := data) (fun i hi => by
    rw [← back i hi]
    exact entry.normal _ (span i hi))
  have kept (indices : List Nat) (start : Machine) : Kept start (indices.foldl
      (fun m i => patchRAM m (p.physical addr + BitVec.ofNat 64 i) ((data >>> (8 * i)).setWidth 8)) start) := by
    induction indices generalizing start with
    | nil => exact .refl _
    | cons i tail ih =>
      have one : Kept start (patchRAM start (p.physical addr + BitVec.ofNat 64 i)
          ((data >>> (8 * i)).setWidth 8)) := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
      exact one.trans (ih _)
  refine ⟨⟨frame.stable.1.trans (kept _ _), frame.stable.2.trans ram⟩, ?_⟩
  intro phys outside
  have same := patch_word_outside (s := t) (physical := p.physical addr) (value := data) (addr := phys)
    (fun i hi equal => outside ⟨addr + BitVec.ofNat 64 i, span i hi, equal.trans (back i hi).symm⟩)
  exact same.trans (frame.outside _ outside)

theorem stack_nat {place : Placement} {s : Machine} {base : Address} (entry : SaveEntry place s base) :
    (stack s).base.toNat = (stackPointer s).toNat - 112 :=
  BitVec.toNat_sub_of_le entry.stackLower

theorem stack_valid {place : Placement} {s : Machine} {base : Address} (entry : SaveEntry place s base) :
    (stack s).Valid := by
  change (stack s).base.toNat + 112 ≤ 2 ^ 64
  rw [stack_nat entry]
  have bound := (stackPointer s).isLt
  have low := entry.stackLower
  omega

theorem spill_slot {place : Placement} {s : Machine} {base : Address} (entry : SaveEntry place s base)
    (i : Nat) (fit : i < 13) : Span (stack s) (slotAddress s i) 8 ∧ (slotAddress s i).toNat % 8 = 0 := by
  have valid := stack_valid entry
  change (stack s).base.toNat + 112 ≤ 2^64 at valid
  constructor
  · intro j hj
    change (stack s).Contains ((stack s).base + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    simp only [Region.Contains, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show 8 * i + j < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show (stack s).base.toNat + (8 * i + j) < 2 ^ 64 by omega)]
    change (stack s).base.toNat ≤ (stack s).base.toNat + (8 * i + j) ∧
      (stack s).base.toNat + (8 * i + j) < (stack s).base.toNat + 112
    omega
  · simp only [slotAddress, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show 8 * i < 2^64 by omega),
      Nat.mod_eq_of_lt (show (stack s).base.toNat + 8 * i < 2^64 by omega), stack_nat entry]
    have align := entry.stackAligned
    have low := entry.stackLower
    omega

theorem prologue_frame {place : Placement} {s : Machine} {base : Address}
    (entry : SaveEntry place s base) (n : Nat) (fit : n ≤ 13) : Frame place s (pushState place s base n) := by
  induction n with
  | zero =>
    exact (((Frame.refl place s).put .nextPC _ (by decide)).put .x2 _ (by decide)).put .PC _ (by decide)
  | succ n ih =>
    obtain ⟨span, aligned⟩ := spill_slot entry n (by omega)
    exact (save_frame_patch entry ((ih (by omega)).put .nextPC _ (by decide)) span aligned).put .PC _ (by decide)


theorem allocate_stack {place : Placement} {s : Machine} {base : Address} (entry : SaveEntry place s base) :
    BodyReplay base (link s) s [observed s base (siteAt 0)] (allocation s base) := by
  let next := put s .nextPC (base + 2#64)
  have sr : next.regs.get? .x2 = some (stackPointer s) :=
    (read_put_other _ _ _ _ (by decide)).trans entry.stackReg
  have readSP : (rX_bits (.Regidx 2#5)).run next = .ok (stackPointer s) next := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read next .x2 (stackPointer s) sr]
  have effect : (executeScalar (.ITYPE (-112, .Regidx 2, .Regidx 2, .ADDI))).run next =
      .ok (.Retire_Success ()) (put next .x2 (stack s).base) := by
    apply add_immediate _ _ _ _ readSP
    change (wX_bits (.Regidx 2) (stackPointer s + (-112#64))).run next = _
    rw [← BitVec.sub_eq_add_neg]
    rfl
  have nextPC : (put next .x2 (stack s).base).regs.get? .nextPC = some (base + 2#64) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 (siteAt 0).offset) := by
    change s.regs.get? .PC = some (base + 0#64)
    rw [BitVec.add_zero]
    exact entry.pc
  have execute : (executeScalar (siteAt 0).scalar).run
      (put s .nextPC (base + BitVec.ofNat 64 (siteAt 0).offset +
        BitVec.ofNat 64 (siteAt 0).encoding.width)) =
      .ok (.Retire_Success ()) (put next .x2 (stack s).base) := by
    change (executeScalar (.ITYPE (-112, .Regidx 2, .Regidx 2, .ADDI))).run
      (put s .nextPC (base + 0#64 + 2#64)) = _
    rw [BitVec.add_zero]
    exact effect
  have step := retire_at (ready_after_save entry (Frame.refl place s)) 0 pc execute nextPC
  change BodyReplay base (link s) s [observed s (base + 0#64) (siteAt 0)] (allocation s base) at step
  rwa [BitVec.add_zero] at step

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

theorem snapshot_ready {p : Placement} {s : Machine} {base : Address} (entry : SaveEntry p s base)
    (current : Machine) (i : Nat) (fit : i < 13)
    (agrees : savedGpr current i = savedGpr s i) :
    (rX_bits (.Regidx (saveIndex i))).run current = .ok (snapshot s i) current := by
  obtain ⟨value, known⟩ := entry.saved i fit
  have valueEq : snapshot s i = value := by simp [snapshot, known]
  rw [valueEq]
  exact run_saved_reg current i fit value (agrees.trans known)

theorem spill_opcode (i : Nat) (fit : i < 13) :
    ∀ j : Fin 67, j.val = i + 1 →
      (siteAt j).offset = 2 + 2 * i ∧ (siteAt j).encoding.width = 2 ∧
      (siteAt j).scalar = .STORE (BitVec.ofNat 12 (8 * i), .Regidx (saveIndex i), .Regidx 2, 8) := by
  intro j index
  have same : j = (⟨i + 1, by omega⟩ : Fin 67) := Fin.ext index
  rw [same]
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, rfl, rfl⟩

theorem spill_one {p : Placement} {s : Machine} {base : Address}
    (entry : SaveEntry p s base) (n : Nat) (fit : n < 13) :
    let index : Fin 67 := ⟨n + 1, by omega⟩
    BodyReplay base (link s) (pushState p s base n)
      [observed (pushState p s base n) (slotPC base n) (siteAt index)] (pushState p s base (n + 1)) := by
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
    unfold slotPC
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
      .ok (.Retire_Success ()) (patchWord advanced (p.physical (slotAddress s n)) (snapshot s n)) := by
    rw [op]
    apply run_store_word _ _ (entry.stackWriteRam advanced advancedFrame.stable _ span aligned) aligned pointer _ snapshotRead
    rw [imm (8 * n) (by omega)]
    rfl
  have effect : (executeScalar (siteAt index).scalar).run
      (put here .nextPC (base + BitVec.ofNat 64 (siteAt index).offset +
        BitVec.ofNat 64 (siteAt index).encoding.width)) =
      .ok (.Retire_Success ()) (patchWord advanced (p.physical (slotAddress s n)) (snapshot s n)) := by
    rw [sitePC, width]
    change (executeScalar (siteAt index).scalar).run (put here .nextPC (slotPC base n + 2#64)) = _
    rw [next]
    exact wordEffect
  have nextPC : (patchWord advanced (p.physical (slotAddress s n)) (snapshot s n)).regs.get? .nextPC =
      some (slotPC base (n + 1)) := by
    rw [word_regs]
    exact read_put _ _ _
  have fetched := retire_at (ready_after_save entry (prologue_frame entry n (by omega))) index pc effect nextPC
  unfold Discv5.RequestsResend.RISCV64.sitePC at fetched
  rw [sitePC] at fetched
  exact fetched

def spillTrace (s : Machine) (base : Address) : Nat → List Access
  | 0 => []
  | n + 1 =>
    if h : n < 13 then
      spillTrace s base n ++ [observe (slotPC base n) (siteAt ⟨n + 1, by omega⟩) (slotAddress s n)]
    else spillTrace s base n

theorem spill_path {p : Placement} {s : Machine} {base : Address}
    (entry : SaveEntry p s base) (n : Nat) (bound : n ≤ 13) :
    BodyReplay base (link s) (allocation s base) (spillTrace s base n) (pushState p s base n) := by
  induction n with
  | zero => exact .done _
  | succ n ih =>
    have fit : n < 13 := by omega
    let j : Fin 67 := ⟨n + 1, by omega⟩
    have observedAddress : effectiveAddress (pushState p s base n) (siteAt j) = slotAddress s n := by
      have scalar := (spill_opcode n fit j rfl).2.2
      unfold effectiveAddress
      rw [scalar]
      change stackPointer (pushState p s base n) + (BitVec.ofNat 12 (8 * n)).signExtend 64 = _
      have sp : stackPointer (pushState p s base n) = (stack s).base := by
        unfold stackPointer
        rw [push_sp]
        rfl
      rw [sp]
      match n with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
      | _ + 13 => omega
    have next := spill_one entry n fit
    change BodyReplay base (link s) (pushState p s base n)
      [observe (slotPC base n) (siteAt j) (effectiveAddress (pushState p s base n) (siteAt j))]
      (pushState p s base (n + 1)) at next
    rw [observedAddress] at next
    simpa only [spillTrace, dif_pos fit] using (ih (by omega)).append next

theorem setup {p : Placement} {s : Machine} {base : Address}
    (entry : SaveEntry p s base) :
    BodyReplay base (link s) s (observed s base (siteAt 0) :: spillTrace s base 13)
      (pushState p s base 13) ∧ Frame p s (pushState p s base 13) :=
  ⟨(allocate_stack entry).append (spill_path entry 13 (by decide)), prologue_frame entry 13 (by decide)⟩

theorem push_preserves (p : Placement) (s : Machine) (base : Address) (r : Register) (other : r ≠ .x2) (pc : r ≠ .PC) (next : r ≠ .nextPC)
    (n : Nat) : (pushState p s base n).regs.get? r = s.regs.get? r := by
  induction n with
  | zero =>
    rw [pushState, allocation, read_put_other _ _ _ _ pc, read_put_other _ _ _ _ other,
      read_put_other _ _ _ _ next]
  | succ n ih =>
    simp only [pushState,read_put_other _ _ _ _ pc,word_regs,read_put_other _ _ _ _ next,ih]

theorem setup_cursor (p : Placement) (s : Machine) (base : Address) :
    let t := pushState p s base 13
    t.regs.get? .PC = some (sitePC base 14) ∧ t.regs.get? .x2 = some (stack s).base ∧
    t.mem = (Discv5.Bucket.RISCV64.spillMemory p s 13).mem ∧
    t.regs.get? .x10 = s.regs.get? .x10 ∧ t.regs.get? .x11 = s.regs.get? .x11 := by
  intro t
  exact ⟨push_pc p s base 13,push_sp p s base 13,Discv5.Bucket.RISCV64.push_mem p s base 13,
    push_preserves p s base .x10 (by decide) (by decide) (by decide) 13,
    push_preserves p s base .x11 (by decide) (by decide) (by decide) 13⟩

end Discv5.RequestsResend.RISCV64
