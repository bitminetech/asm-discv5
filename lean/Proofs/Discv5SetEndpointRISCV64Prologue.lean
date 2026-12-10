import Proofs.Discv5SetEndpointRISCV64Stack
import Proofs.Discv5BucketRISCV64Spills

noncomputable section
namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view patchWord savedGpr add_immediate patch_word_outside)

abbrev saveIndex := Discv5.Bucket.RISCV64.saveIndex
abbrev snapshot := Discv5.Bucket.RISCV64.snapshot

def spillMemory (p : Placement) (s : Machine) : Nat → Machine
  | 0 => s
  | n+1 => patchWord (spillMemory p s n) (p.physical (spillSlot s n)) (snapshot s n)

def allocation (s : Machine) (base : Address) : Machine :=
  put (put (put s .nextPC (base + 2#64)) .x2 (localStack s).base) .PC (base + 2#64)

def slotPC (base : Address) (n : Nat) : Address := base + BitVec.ofNat 64 (2 + 2 * n)

def pushState (p : Placement) (s : Machine) (base : Address) : Nat → Machine
  | 0 => allocation s base
  | n+1 =>
    let following := slotPC base (n+1)
    let before := put (pushState p s base n) .nextPC following
    let stored := patchWord before (p.physical (spillSlot s n)) (snapshot s n)
    put stored .PC following

theorem spill_frame {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (n : Nat) (fit : n ≤ 13) : Frame p s (spillMemory p s n) := by
  induction n with
  | zero => exact .refl p s
  | succ n ih =>
    obtain ⟨span, aligned⟩ := spill_slot entry n (by omega)
    exact (ih (by omega)).patchWord entry (snapshot s n)
      (fun i hi => ⟨stack s,by simp [writeRegions],span i hi⟩) aligned

theorem prologue_frame {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (n : Nat) (fit : n ≤ 13) : Frame p s (pushState p s base n) := by
  induction n with
  | zero =>
    exact (((Frame.refl p s).put .nextPC _ (by decide)).put .x2 _ (by decide)).put .PC _ (by decide)
  | succ n ih =>
    obtain ⟨span, aligned⟩ := spill_slot entry n (by omega)
    exact (((ih (by omega)).put .nextPC _ (by decide)).patchWord entry (snapshot s n)
      (fun i hi => ⟨stack s,by simp [writeRegions],span i hi⟩) aligned).put .PC _ (by decide)

/-- Saving callee registers cannot change a readable byte outside the stack. -/
theorem spill_preserves_readable {place : Placement} {s : Machine} {base a : Address}
    (entry : Entry place s base) (readable : Readable s base a) (away : ¬(stack s).Contains a)
    (n : Nat) (fit : n ≤ 13) :
    (view place (spillMemory place s n)).byteAt a = (view place s).byteAt a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨span, aligned⟩ := spill_slot entry n (by omega)
    have owned : ∀ i < 8, Writable s (spillSlot s n + BitVec.ofNat 64 i) :=
      fun i hi => ⟨stack s, by simp [writeRegions], span i hi⟩
    have apart (i : Nat) (hi : i < 8) : place.physical a ≠ place.physical (spillSlot s n) + BitVec.ofNat 64 i := by
      rw [← entry.platform.contiguous _ owned aligned i hi]
      apply Ne.symm
      apply entry.platform.backingSeparate _ _ ?_ (owned i hi) (.inl readable)
      intro eq
      exact away (eq ▸ span i hi)
    have unchanged := patch_word_outside (s := spillMemory place s n)
      (physical := place.physical (spillSlot s n)) (value := snapshot s n) (addr := place.physical a) apart
    apply Eq.trans _ (ih (by omega))
    exact congrArg (fun b : Option (BitVec 8) => b.getD 0) unchanged

theorem allocate_stack {place : Placement} {s : Machine} {base : Address} (entry : Entry place s base) :
    Replay place base (link s) s [.caller (observe s (sitePC base 0) (siteAt 0))] (allocation s base) := by
  let next := put s .nextPC (base + 2#64)
  have sr : next.regs.get? .x2 = some (stackPointer s) :=
    (read_put_other _ _ _ _ (by decide)).trans entry.stackReg
  have readSP : (rX_bits (.Regidx 2#5)).run next = .ok (stackPointer s) next := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read next .x2 (stackPointer s) sr]
  have effect : (executeScalar (.ITYPE (-128, .Regidx 2, .Regidx 2, .ADDI))).run next =
      .ok (.Retire_Success ()) (put next .x2 (localStack s).base) := by
    apply add_immediate _ _ _ _ readSP
    change (wX_bits (.Regidx 2) (stackPointer s + (-128#64))).run next = _
    rw [← BitVec.sub_eq_add_neg]
    rfl
  have nextPC : (put next .x2 (localStack s).base).regs.get? .nextPC = some (base + 2#64) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 (siteAt 0).offset) := by
    change s.regs.get? .PC = some (base + 0#64)
    rw [BitVec.add_zero]
    exact entry.pc
  have execute : (executeScalar (siteAt 0).scalar).run
      (put s .nextPC (base + BitVec.ofNat 64 (siteAt 0).offset +
        BitVec.ofNat 64 (siteAt 0).encoding.width)) =
      .ok (.Retire_Success ()) (put next .x2 (localStack s).base) := by
    change (executeScalar (.ITYPE (-128, .Regidx 2, .Regidx 2, .ADDI))).run
      (put s .nextPC (base + 0#64 + 2#64)) = _
    rw [BitVec.add_zero]
    exact effect
  exact retire_at 0 entry (Frame.refl place s) pc execute nextPC


end Discv5.SetEndpoint.RISCV64
