import ImportedProofs.Discv5ChallengeNew.RISCV64.RandomAdmission

namespace Discv5.ChallengeNew.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (saveLocations run_eager SamePermission step_keeps_permissions)
open Discv5.Random.RISCV64 (entered entry_registers wholeFrame localFrame stack_region_inside)
open Discv5.Random.RISCV64 (permission_canRead)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.AES128GCMAD.RISCV64 (Writable)
open Discv5.MessageDecrypt.RISCV64 (childView child_writable)

theorem random_stack_positions {initial current : CPU}
    (depth : 800 ≤ (initial.reg 2).toNat) (aligned : (initial.reg 2).toNat % 16 = 0)
    (sp : current.reg 2 = frame initial) :
    let saved := Discv5.Reseed.RISCV64.frame current
    saved.toNat = (initial.reg 2).toNat - 320 ∧
      480 ≤ saved.toNat ∧ saved.toNat + 208 ≤ 2^64 ∧ saved.toNat % 16 = 0 := by
  have wrapperNat : (frame initial).toNat = (initial.reg 2).toNat - 112 := by
    unfold frame
    rw [← BitVec.sub_eq_add_neg, BitVec.toNat_sub_of_le]
    · rfl
    · change 112 ≤ (initial.reg 2).toNat; omega
  have size := (initial.reg 2).isLt
  have room : (208#64).toNat ≤ (current.reg 2).toNat := by
    rw [sp, wrapperNat]
    change 208 ≤ (initial.reg 2).toNat - 112
    omega
  dsimp only
  unfold Discv5.Reseed.RISCV64.frame
  rw [BitVec.toNat_sub_of_le room, sp, wrapperNat]
  have shift : (208#64).toNat = 208 := rfl
  rw [shift]
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem run_keeps_permissions (code : List Instruction) (s : CPU) :
    SamePermission s (run code s) := by
  induction code generalizing s with
  | nil => exact fun _ => rfl
  | cons step rest ih => exact fun a =>
    (step_keeps_permissions step s a).trans (ih (step.step s) a)

theorem random_stack_permissions {layout ordinary p linked initial machine current}
    (entry : Entry layout ordinary p linked initial machine)
    (resources : StageResources linked initial current)
    (sp : current.reg 2 = frame initial) :
    Writable (childView (randomScope linked initial current) current).mem (wholeFrame (entered linked current)) := by
  let opened := entered linked current
  have started : opened.reg 2 = Discv5.Reseed.RISCV64.frame current :=
    (entry_registers linked current).1
  have ⟨_, bottom, top, _⟩ := random_stack_positions entry.stackDepth entry.stackAligned sp
  rw [← started] at bottom top
  have wholeFits : (wholeFrame opened).Valid := by
    change (opened.reg 2 - 480#64).toNat + 688 ≤ 2^64
    rw [BitVec.toNat_sub_of_le bottom]
    have bytes : (480#64).toNat = 480 := rfl
    rw [bytes]
    omega
  have stack (a : Addr) (inside : (wholeFrame opened).Contains a) : (wholeStack initial).Contains a :=
    random_stack_loan entry.stackDepth sp a inside
  have one (a : Addr) : a.toNat % (.byte : Width).bytes = 0 := by
    change a.toNat % 1 = 0
    omega
  have atByte (a : Addr) (i : Nat) (within : i < (.byte : Width).bytes) :
      a + BitVec.ofNat 64 i = a := by
    have : i = 0 := by change i < 1 at within; omega
    subst i
    exact BitVec.add_zero _
  have borrowed : Writable current.mem (wholeFrame opened) := by
    refine ⟨⟨wholeFits, ?_⟩, ?_⟩
    · intro a inside
      have h := original_access entry resources a .byte (one a) (fun i within => by
        rw [atByte a i within]
        exact ⟨wholeStack initial, by simp, stack a inside⟩)
      exact (Bool.and_eq_true_iff.mp h).2
    · intro a inside
      have h := updated_access entry resources a .byte (one a) (fun i within => by
        rw [atByte a i within]
        exact ⟨wholeStack initial, by simp [writeLoans], stack a inside⟩)
      exact (Bool.and_eq_true_iff.mp h).2
  exact child_writable borrowed (fun _ inside => Or.inl inside)

theorem random_child_stack_permits {layout ordinary p linked initial machine current}
    (entry : Entry layout ordinary p linked initial machine)
    (resources : StageResources linked initial current)
    (sp : current.reg 2 = frame initial) :
    let child := childView (randomScope linked initial current) current
    (∀ (place : Reg × Nat), place ∈ saveLocations →
      (Access.write (Discv5.Reseed.RISCV64.frame child + BitVec.ofNat 64 place.2) .double).permitted child.mem = true) ∧
    (∀ (place : Reg × Nat), place ∈ saveLocations →
      (entered linked child).mem.canRead (Discv5.Reseed.RISCV64.frame child + BitVec.ofNat 64 place.2) 8 = true) := by
  dsimp only
  let child := childView (randomScope linked initial current) current
  let opened := entered linked current
  have started : opened.reg 2 = Discv5.Reseed.RISCV64.frame current :=
    (entry_registers linked current).1
  have ⟨_, bottom, top, aligned⟩ := random_stack_positions entry.stackDepth entry.stackAligned sp
  rw [← started] at bottom top aligned
  have fit : (localFrame opened).Valid := top
  have held : Writable child.mem (localFrame opened) := by
    have whole := random_stack_permissions entry resources sp
    exact ⟨⟨fit, fun a inside => whole.toReadable.bytes a (stack_region_inside opened bottom a inside)⟩,
      fun a inside => whole.writes a (stack_region_inside opened bottom a inside)⟩
  have footprint (place : Reg × Nat) (inSave : place ∈ saveLocations) (i : Nat) (iFit : i < 8) :
      (localFrame opened).Contains (opened.reg 2 + BitVec.ofNat 64 place.2 + BitVec.ofNat 64 i) := by
    have placeFit := (save_locations_fit place inSave).1
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ fit _ (by change place.2 + i < 208; omega)
  constructor
  · intro place saved
    have placeFit := (save_locations_fit place saved).1
    have placeAligned := (save_locations_fit place saved).2
    change (Access.write (Discv5.Reseed.RISCV64.frame current + BitVec.ofNat 64 place.2) .double).permitted child.mem = true
    rw [← started]
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
    refine ⟨?_, write_span _ _ _ (fun i within => held.writes _ (footprint place saved i within))⟩
    have spanLimit : (opened.reg 2).toNat + place.2 < 2^64 := by omega
    have placeLimit : place.2 < 2^64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt placeLimit, Nat.mod_eq_of_lt spanLimit]
    omega
  · intro place saved
    change (entered linked child).mem.canRead
      (Discv5.Reseed.RISCV64.frame current + BitVec.ofNat 64 place.2) 8 = true
    rw [← started]
    exact permission_canRead (run_keeps_permissions _ _) (run_eager _ _) _ _
      (read_span _ _ _ (fun i within => held.toReadable.bytes _ (footprint place saved i within)))

end Discv5.ChallengeNew.RISCV64
