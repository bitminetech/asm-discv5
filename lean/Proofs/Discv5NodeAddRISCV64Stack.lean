import Proofs.Discv5NodeAddRISCV64Execute
import Proofs.Discv5BucketRISCV64Spills

namespace Discv5.NodeAdd.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement patchWord patch_word_frame patch_word_outside word_regs)

theorem stack_nat {p : Placement} {s : Machine} {base : Address} {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) :
    (stack s).base.toNat = (stackPointer s).toNat - 256 :=
  BitVec.toNat_sub_of_le entry.stackBelow

theorem local_stack_nat {p : Placement} {s : Machine} {base : Address} {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) :
    (localStack s).base.toNat = (stackPointer s).toNat - 144 :=
  BitVec.toNat_sub_of_le (show (144#64).toNat ≤ (stackPointer s).toNat by
    have h := entry.stackBelow
    simp only [BitVec.toNat_ofNat] at *
    omega)

theorem stack_valid {p : Placement} {s : Machine} {base : Address} {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) :
    (stack s).Valid := by
  change (stack s).base.toNat + 256 ≤ 2^64
  rw [stack_nat entry]
  have bound := (stackPointer s).isLt
  have low := entry.stackBelow
  omega

theorem local_stack_valid {p : Placement} {s : Machine} {base : Address} {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) :
    (localStack s).Valid := by
  change (localStack s).base.toNat + 144 ≤ 2^64
  rw [local_stack_nat entry]
  have bound := (stackPointer s).isLt
  have low := entry.stackBelow
  omega

theorem local_stack_inside {p : Placement} {s : Machine} {base a : Address} {enr : EthLib.Networking.Enr.Enr}
    (entry : Entry p s base enr) (inside : (localStack s).Contains a) : (stack s).Contains a := by
  change (localStack s).base.toNat ≤ a.toNat ∧ a.toNat < (localStack s).base.toNat + 144 at inside
  change (stack s).base.toNat ≤ a.toNat ∧ a.toNat < (stack s).base.toNat + 256
  rw [stack_nat entry, local_stack_nat entry] at *
  have low := entry.stackBelow
  omega

theorem spill_slot {p : Placement} {s : Machine} {base : Address} {enr : EthLib.Networking.Enr.Enr}
    (entry : Entry p s base enr) (i : Nat) (fit : i < 13) :
    Span (stack s) (savedSlot s i) 8 ∧ (savedSlot s i).toNat % 8 = 0 := by
  have valid := local_stack_valid entry
  change (localStack s).base.toNat + 144 ≤ 2^64 at valid
  constructor
  · intro j hj
    apply local_stack_inside entry
    change (localStack s).Contains ((localStack s).base + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    simp only [Region.Contains, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show 8 * i + j < 2^64 by omega),
      Nat.mod_eq_of_lt (show (localStack s).base.toNat + (8 * i + j) < 2^64 by omega)]
    change (localStack s).base.toNat ≤ (localStack s).base.toNat + (8 * i + j) ∧
      (localStack s).base.toNat + (8 * i + j) < (localStack s).base.toNat + 144
    omega
  · change ((localStack s).base + BitVec.ofNat 64 (8 * i)).toNat % 8 = 0
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show 8 * i < 2^64 by omega),
      Nat.mod_eq_of_lt (show (localStack s).base.toNat + 8 * i < 2^64 by omega), local_stack_nat entry]
    have align := entry.stackAligned
    have low := entry.stackBelow
    omega

theorem Frame.patchWord {p : Placement} {s t : Machine} {base a : Address} {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr)
    (frame : Frame p s t) (word : Address)
    (owned : ∀ i < 8, Writable p s (a + BitVec.ofNat 64 i)) (aligned : a.toNat % 8 = 0) :
    Frame p s (Discv5.Bucket.RISCV64.patchWord t (p.physical a) word) := by
  have contiguous (i : Nat) (fit : i < 8) := entry.platform.writeContiguous a 8 (.inr rfl) owned aligned i fit
  have memory := patch_word_frame (s := t) (physical := p.physical a) (value := word) (fun i fit => by
    rw [← contiguous i fit]
    exact (entry.platform.writeGrant _ (owned i fit)).2)
  have regs : Kept t (Discv5.Bucket.RISCV64.patchWord t (p.physical a) word) :=
    ⟨fun _ _ => by rw [word_regs], rfl, rfl, rfl, rfl⟩
  refine ⟨⟨Kept.trans frame.1.1 regs, frame.1.2.trans memory⟩, ?_⟩
  intro physical outside
  have same := patch_word_outside (s := t) (physical := p.physical a) (value := word) (addr := physical)
    (fun i fit alias => outside ⟨_, owned i fit, (contiguous i fit).trans alias.symm⟩)
  exact same.trans (frame.2 physical outside)

theorem Frame.inputByte {p : Placement} {s t : Machine} {base a : Address} {enr : EthLib.Networking.Enr.Enr}
    (entry : Entry p s base enr) (frame : Frame p s t) (reads : Readable p s a)
    (outside : ¬Writable p s a) :
    (Discv5.Bucket.RISCV64.view p t).byteAt a = (Discv5.Bucket.RISCV64.view p s).byteAt a := by
  apply congrArg (fun v : Option (BitVec 8) => v.getD 0)
  apply frame.2
  rintro ⟨address, owns, alias⟩
  have distinct : address ≠ a := fun same => outside (same ▸ owns)
  exact entry.platform.backingSeparate address a distinct owns (.inl reads) alias

theorem endpoint_buffer_geometry {p : Placement} {s : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) :
    (endpointBuffer s).Valid ∧ (endpointBuffer s).base.toNat % 8 = 0 ∧
    ∀ a, (endpointBuffer s).Contains a → (stack s).Contains a := by
  have lo := local_stack_nat entry
  have low := entry.stackBelow
  have bound := (stackPointer s).isLt
  have aligned := entry.stackAligned
  have offs : (endpointBuffer s).base.toNat = (localStack s).base.toNat + 112 := by
    change ((localStack s).base + 112#64).toNat = (localStack s).base.toNat + 112
    rw [BitVec.toNat_add]
    change ((localStack s).base.toNat + 112) % 2^64 = _
    rw [Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · change (endpointBuffer s).base.toNat + 32 ≤ 2^64
    omega
  · omega
  · intro a inside
    apply local_stack_inside entry
    change (endpointBuffer s).base.toNat ≤ a.toNat ∧ a.toNat < (endpointBuffer s).base.toNat + 32 at inside
    change (localStack s).base.toNat ≤ a.toNat ∧ a.toNat < (localStack s).base.toNat + 144
    omega

theorem enr_field_region {p : Placement} {s : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) {a : Address}
    (inside : (Discv5.ENREndpoint.RISCV64.input (enrBase s)).Contains a) :
    (enrInput s).Contains a := by
  have valid := entry.readValid (enrInput s) (by simp [readRegions])
  change (enrBase s).toNat + 128 ≤ 2^64 at valid
  change ((enrBase s) + 80#64).toNat ≤ a.toNat ∧ a.toNat < ((enrBase s) + 80#64).toNat + 48 at inside
  rw [BitVec.toNat_add] at inside
  change (((enrBase s).toNat + 80) % 2^64 ≤ a.toNat ∧
    a.toNat < ((enrBase s).toNat + 80) % 2^64 + 48) at inside
  rw [Nat.mod_eq_of_lt (by omega)] at inside
  change (enrBase s).toNat ≤ a.toNat ∧ a.toNat < (enrBase s).toNat + 128
  omega

end Discv5.NodeAdd.RISCV64
