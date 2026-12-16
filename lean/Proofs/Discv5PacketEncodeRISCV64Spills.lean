import Proofs.Discv5PacketEncodeRISCV64Save
import Proofs.Discv5BucketRISCV64Spills

noncomputable section

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stackPointer savedGpr Stable OrdinaryWordWrite volatile advanceData)
open Discv5.NodeFind.RISCV64 (executeScalar)
open Discv5.StoreBE.RISCV64 (patchRAM)
open Discv5.Bucket.RISCV64 (Kept patchWord patch_word_frame patch_word_outside
  word_regs snapshot saveIndex run_store_word saved_put)

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

variable {linked : LinkedImage} {stop : Address}

def stack (s : Machine) : Region := ⟨stackPointer s - 2464#64,2464⟩

def slotAddress (s : Machine) (i : Nat) : Address :=
  (stack s).base + BitVec.ofNat 64 (8 * i)

def slotPC (base : Address) (n : Nat) : Address := base + BitVec.ofNat 64 (8 + 2 * n)

def pushState (place : Placement) (s : Machine) (base : Address) : Nat → Machine
  | 0 => allocated s base
  | n + 1 =>
    let following := slotPC base (n + 1)
    let before := put (pushState place s base n) .nextPC following
    let stored := patchWord before (place.physical (slotAddress s n)) (snapshot s n)
    put stored .PC following

def OwnsPhysical (place : Placement) (state : Machine) (physical : Address) : Prop :=
  ∃ addr, (stack state).Contains addr ∧ physical = place.physical addr

structure Frame (place : Placement) (initial current : Machine) : Prop where
  stable : Stable place initial current
  outside : ∀ physical, ¬ OwnsPhysical place initial physical →
    current.mem[physical.toNat]? = initial.mem[physical.toNat]?

theorem Frame.refl (placement : Placement) (s : Machine) : Frame placement s s :=
  ⟨⟨.refl s, .refl _ _⟩, fun _ _ => rfl⟩

theorem Frame.put {p : Placement} {s t : Machine} (frame : Frame p s t)
    (r : Register) (value : RegisterType r) (canWrite : volatile r = true) :
    Frame p s (put t r value) := by
  refine ⟨⟨frame.stable.1.trans ⟨?_, rfl, rfl, rfl, rfl⟩, frame.stable.2⟩, frame.outside⟩
  intro other unchanged
  apply read_put_other
  intro equal
  subst other
  simp [canWrite] at unchanged

structure SaveEntry (linked : LinkedImage) (p : Placement) (s : Machine) (base stop : Address) : Prop where
  pc : s.regs.get? .PC = some base
  stackReg : s.regs.get? .x2 = some (stackPointer s)
  stackLower : 2464 ≤ (stackPointer s).toNat
  stackAligned : (stackPointer s).toNat % 16 = 0
  saved : ∀ i < 13, ∃ v, savedGpr s i = some v
  callerValid : (callerCode base).Valid
  alignment : base.toNat % 4 = 0
  outside : ¬(callerCode base).Contains stop
  callerLoaded : ImageMapped (view p s) base (image linked)
  profile : ∀ t, Stable p s t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧ (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetchRam : ∀ t, Stable p s t → ∀ a width, (width = 2 ∨ width = 4) → Span (callerCode base) a width →
    OrdinaryRead (view p t) t a width (.InstructionFetch ())
  stackWriteRam : ∀ t, Stable p s t → ∀ addr, Span (stack s) addr 8 →
    addr.toNat % 8 = 0 → OrdinaryWordWrite t addr (p.physical addr)
  normal : ∀ addr, (stack s).Contains addr → p.ordinary (p.physical addr)
  contiguous : ∀ addr, Span (stack s) addr 8 → addr.toNat % 8 = 0 → ∀ i < 8,
    p.physical (addr + BitVec.ofNat 64 i) = p.physical addr + BitVec.ofNat 64 i
  disjoint : ∀ a b, (callerCode base).Contains a → (stack s).Contains b → p.physical a ≠ p.physical b

theorem ready_after_save {p : Placement} {s t : Machine} {base : Address}
    (entry : SaveEntry linked p s base stop) (frame : Frame p s t) : Ready linked p t base stop := by
  obtain ⟨zc,pads⟩ := entry.profile t frame.stable
  refine ⟨entry.callerValid,entry.alignment,entry.outside,?_,zc,pads,entry.fetchRam t frame.stable⟩
  intro i hi
  have own : (callerCode base).Contains (base + BitVec.ofNat 64 i) := by
    apply offset_in_region entry.callerValid
    rw [image_extent] at hi
    change i < 534 at hi
    change i < 536
    omega
  have eq := frame.outside (p.physical (base + BitVec.ofNat 64 i))
    (fun ⟨loan, granted, eq⟩ => entry.disjoint _ loan own granted eq)
  exact (congrArg (fun o : Option (BitVec 8) => o.getD 0) eq).trans (entry.callerLoaded i hi)

theorem save_frame_patch {p : Placement} {s t : Machine} {base addr data : Address}
    (entry : SaveEntry linked p s base stop) (frame : Frame p s t) (span : Span (stack s) addr 8)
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

theorem stack_nat {place : Placement} {s : Machine} {base : Address} (entry : SaveEntry linked place s base stop) :
    (stack s).base.toNat = (stackPointer s).toNat - 2464 :=
  BitVec.toNat_sub_of_le entry.stackLower

theorem stack_valid {place : Placement} {s : Machine} {base : Address} (entry : SaveEntry linked place s base stop) :
    (stack s).Valid := by
  change (stack s).base.toNat + 2464 ≤ 2 ^ 64
  rw [stack_nat entry]
  have bound := (stackPointer s).isLt
  have low := entry.stackLower
  omega

theorem spill_slot {place : Placement} {s : Machine} {base : Address} (entry : SaveEntry linked place s base stop)
    (i : Nat) (fit : i < 13) : Span (stack s) (slotAddress s i) 8 ∧ (slotAddress s i).toNat % 8 = 0 := by
  have valid := stack_valid entry
  change (stack s).base.toNat + 2464 ≤ 2^64 at valid
  constructor
  · intro j hj
    change (stack s).Contains ((stack s).base + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    simp only [Region.Contains, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show 8 * i + j < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show (stack s).base.toNat + (8 * i + j) < 2 ^ 64 by omega)]
    change (stack s).base.toNat ≤ (stack s).base.toNat + (8 * i + j) ∧
      (stack s).base.toNat + (8 * i + j) < (stack s).base.toNat + 2464
    omega
  · simp only [slotAddress, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show 8 * i < 2^64 by omega),
      Nat.mod_eq_of_lt (show (stack s).base.toNat + 8 * i < 2^64 by omega), stack_nat entry]
    have align := entry.stackAligned
    have low := entry.stackLower
    omega

theorem advance_frame {p : Placement} {s t : Machine} (frame : Frame p s t)
    (pc : Address) (r : Register) (v : RegisterType r) (ok : volatile r = true) :
    Frame p s (advanceData t pc r v) :=
  ((frame.put .nextPC _ (by decide)).put r _ ok).put .PC _ (by decide)

theorem high_frame (p : Placement) (s : Machine) (base : Address) : Frame p s (highPart s base) :=
  advance_frame (.refl p s) _ .x5 _ (by decide)

theorem combined_frame (p : Placement) (s : Machine) (base : Address) : Frame p s (combined s base) :=
  advance_frame (high_frame p s base) _ .x5 _ (by decide)

theorem allocation_frame (p : Placement) (s : Machine) (base : Address) : Frame p s (allocated s base) :=
  advance_frame (combined_frame p s base) _ .x2 _ (by decide)

theorem prologue_frame {place : Placement} {s : Machine} {base : Address}
    (entry : SaveEntry linked place s base stop) (n : Nat) (fit : n ≤ 13) : Frame place s (pushState place s base n) := by
  induction n with
  | zero =>
    exact allocation_frame place s base
  | succ n ih =>
    obtain ⟨span, aligned⟩ := spill_slot entry n (by omega)
    exact (save_frame_patch entry ((ih (by omega)).put .nextPC _ (by decide)) span aligned).put .PC _ (by decide)

private theorem saved_scratch {s : Machine} (val : Address) (i : Nat) :
    savedGpr (put s .x5 val) i = savedGpr s i := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
    exact read_put_other _ _ _ _ (by decide)
  | _ + 13 => rfl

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
  | zero => simp only [pushState, allocated, combined, highPart, advanceData, saved_scratch, saved_put .PC _ _ (.inl rfl),
      saved_put .x2 _ _ (.inr (.inr rfl)), saved_put .nextPC _ _ (.inr (.inl rfl))]
  | succ n ih => simp only [pushState, saved_put .PC _ _ (.inl rfl),
      saved_word_unchanged, saved_put .nextPC _ _ (.inr (.inl rfl)), ih]

theorem push_pc (place : Placement) (s : Machine) (base : Address) (n : Nat) :
    (pushState place s base n).regs.get? .PC = some (slotPC base n) := by
  cases n <;> exact read_put _ _ _

theorem push_sp (place : Placement) (s : Machine) (base : Address) (n : Nat) :
    (pushState place s base n).regs.get? .x2 = some (stack s).base := by
  induction n with
  | zero =>
    unfold pushState allocated advanceData
    rw [read_put_other _ _ _ _ (by decide), read_put]
    rfl
  | succ n ih =>
    unfold pushState
    rw [read_put_other _ _ _ _ (by decide), word_regs, read_put_other _ _ _ _ (by decide)]
    exact ih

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

theorem snapshot_ready {p : Placement} {s : Machine} {base : Address} (entry : SaveEntry linked p s base stop)
    (current : Machine) (i : Nat) (fit : i < 13)
    (agrees : savedGpr current i = savedGpr s i) :
    (rX_bits (.Regidx (saveIndex i))).run current = .ok (snapshot s i) current := by
  obtain ⟨value, known⟩ := entry.saved i fit
  have valueEq : snapshot s i = value := by simp [snapshot, known]
  rw [valueEq]
  exact run_saved_reg current i fit value (agrees.trans known)

theorem spill_opcode (linked : LinkedImage) (i : Nat) (fit : i < 13) :
    ∀ j : SiteIndex, j.val = i + 3 →
      (siteAt linked j).offset = 8 + 2 * i ∧ (siteAt linked j).encoding.width = 2 ∧
      (siteAt linked j).scalar = .STORE (BitVec.ofNat 12 (8 * i), .Regidx (saveIndex i), .Regidx 2, 8) := by
  intro j index
  have same : j = (⟨i + 3, by omega⟩ : SiteIndex) := Fin.ext index
  rw [same]
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, rfl, rfl⟩

theorem spill_one {p : Placement} {s : Machine} {base : Address}
    (entry : SaveEntry linked p s base stop) (n : Nat) (fit : n < 13) :
    let index : SiteIndex := ⟨n + 3, by omega⟩
    BodyReplay linked base stop (pushState p s base n)
      [(pushState p s base n,siteAt linked index)] (pushState p s base (n + 1)) := by
  intro index
  let here := pushState p s base n
  let advanced := put here .nextPC (slotPC base (n + 1))
  have ⟨offset, width, op⟩ := spill_opcode linked n fit index rfl
  have sitePC : base + BitVec.ofNat 64 (siteAt linked index).offset = slotPC base n := by
    rw [offset]
    rfl
  have pc : here.regs.get? .PC = some (base + BitVec.ofNat 64 (siteAt linked index).offset) := by
    rw [sitePC]
    exact push_pc p s base n
  have next : slotPC base n + 2#64 = slotPC base (n + 1) := by
    unfold slotPC
    rw [BitVec.add_assoc]
    change base + (BitVec.ofNat 64 (8 + 2 * n) + BitVec.ofNat 64 2) = _
    rw [← BitVec.ofNat_add, show 8 + 2 * n + 2 = 8 + 2 * (n + 1) by omega]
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
  have wordEffect : (executeScalar (siteAt linked index).scalar).run advanced =
      .ok (.Retire_Success ()) (patchWord advanced (p.physical (slotAddress s n)) (snapshot s n)) := by
    rw [op]
    apply run_store_word _ _ (entry.stackWriteRam advanced advancedFrame.stable _ span aligned) aligned pointer _ snapshotRead
    rw [imm (8 * n) (by omega)]
    rfl
  have effect : (executeScalar (siteAt linked index).scalar).run
      (put here .nextPC (base + BitVec.ofNat 64 (siteAt linked index).offset +
        BitVec.ofNat 64 (siteAt linked index).encoding.width)) =
      .ok (.Retire_Success ()) (patchWord advanced (p.physical (slotAddress s n)) (snapshot s n)) := by
    rw [sitePC, width]
    change (executeScalar (siteAt linked index).scalar).run (put here .nextPC (slotPC base n + 2#64)) = _
    rw [next]
    exact wordEffect
  have nextPC : (patchWord advanced (p.physical (slotAddress s n)) (snapshot s n)).regs.get? .nextPC =
      some (slotPC base (n + 1)) := by
    rw [word_regs]
    exact read_put _ _ _
  exact retire_at (ready_after_save entry (prologue_frame entry n (by omega))) index pc effect nextPC

def spillTrace (linked : LinkedImage) (p : Placement) (s : Machine) (base : Address) :
    Nat → List (Machine × Site)
  | 0 => []
  | n + 1 =>
    if h : n < 13 then
      spillTrace linked p s base n ++ [(pushState p s base n,siteAt linked ⟨n+3,by omega⟩)]
    else spillTrace linked p s base n

theorem spill_path {p : Placement} {s : Machine} {base : Address}
    (entry : SaveEntry linked p s base stop) (n : Nat) (bound : n ≤ 13) :
    BodyReplay linked base stop (allocated s base) (spillTrace linked p s base n) (pushState p s base n) := by
  induction n with
  | zero => exact .done _
  | succ n ih =>
    have fit : n < 13 := by omega
    rw [spillTrace,dif_pos fit]
    exact (ih (by omega)).append (spill_one entry n fit)

theorem setup {p : Placement} {s : Machine} {base : Address} (entry : SaveEntry linked p s base stop) :
    BodyReplay linked base stop s (allocationTrace linked s base ++ spillTrace linked p s base 13)
      (pushState p s base 13) ∧
    (pushState p s base 13).regs.get? .PC = some (sitePC linked base 16) ∧
    (pushState p s base 13).regs.get? .x2 = some (stackPointer s - 2464#64) ∧
    Frame p s (pushState p s base 13) := by
  have a := allocate_stack (ready_after_save entry (.refl p s))
    (ready_after_save entry (high_frame p s base)) (ready_after_save entry (combined_frame p s base))
    entry.pc entry.stackReg
  exact ⟨a.1.append (spill_path entry 13 (by decide)),push_pc p s base 13,
    push_sp p s base 13,prologue_frame entry 13 (by decide)⟩

end Discv5.PacketEncode.RISCV64
