import Proofs.Discv5EmitRecordRISCV64ActionEntry
import Proofs.Discv5NodeRemoveRISCV64Layout

namespace Discv5.EmitRecord.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view patch_word_outside)
open Discv5.Model.NodeRemove.RISCV64 (mappedBytes_congr_at)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

private theorem spill_outside {p : Placement} {s : Machine} {actual : Nat} {base phys : Address}
    (entry : Entry p actual s base) (n : Nat) (fits : n ≤ 13)
    (away : ∀ a, (stack s).Contains a → p.physical a ≠ phys) :
    (spillMemory p s n).mem[phys.toNat]? = s.mem[phys.toNat]? := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨span, align⟩ := spill_slot entry n (by omega)
    unfold Discv5.Bucket.RISCV64.spillMemory
    rw [patch_word_outside, ih (by omega)]
    intro j fit same
    have linear := entry.platform.contiguous _ (fun i hi => .inl (.inl (span i hi))) align j fit
    exact away _ (span j fit) (linear.trans same.symm)

theorem put_mem (s : Machine) (r : Register) (value : RegisterType r) :
    (put s r value).mem = s.mem := rfl

theorem action_memory {p : Placement} {s : Machine} {actual : Nat} {base phys : Address}
    (entry : Entry p actual s base)
    (away : ∀ a, (stack s).Contains a → p.physical a ≠ phys) :
    (actionStart p s base).mem[phys.toNat]? = s.mem[phys.toNat]? := by
  have cursor := (prepare entry).2
  rw [actionStart, entered, put_mem, put_mem, put_mem, cursor.memory]
  exact spill_outside entry 13 (by decide) away

theorem action_readonly {p : Placement} {s : Machine} {actual : Nat} {base a : Address}
    (entry : Entry p actual s base) (loan : TextLoan base a ∨ ReadOnly p s a) :
    (view p (actionStart p s base)).byteAt a = (view p s).byteAt a :=
  congrArg (fun value : Option (BitVec 8) => value.getD 0)
    (action_memory (phys := p.physical a) entry
      (fun b inStack equal => entry.platform.readBlind a b loan (.inl (.inl inStack)) equal.symm))

theorem action_buffer_byte {p : Placement} {s : Machine} {actual : Nat} {base a : Address}
    (entry : Entry p actual s base) (loan : (Discv5.Action.RISCV64.bufferLoan p s).Contains a) :
    (view p (actionStart p s base)).byteAt a = (view p s).byteAt a := by
  have memory := action_memory (phys := p.physical a) entry (fun b inStack equal => by
    have same := entry.platform.writeDistinct b a (.inl (.inl inStack)) (.inr loan) equal
    exact (entry.stackApart b (.inl inStack)).2.2 (same ▸ loan))
  exact congrArg (fun value : Option (BitVec 8) => value.getD 0) memory

structure ActionMemory (p : Placement) (s : Machine) (base : Address) : Prop where
  scratch : Discv5.Action.RISCV64.argScratch (actionStart p s base) = Discv5.Action.RISCV64.argScratch s
  buffer : Discv5.Action.RISCV64.buffer p (actionStart p s base) = Discv5.Action.RISCV64.buffer p s
  capacity : Discv5.Action.RISCV64.capacity p (actionStart p s base) = Discv5.Action.RISCV64.capacity p s
  used : Discv5.Action.RISCV64.used p (actionStart p s base) = Discv5.Action.RISCV64.used p s

theorem action_memory_values {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) : ActionMemory p s base := by
  let a := actionStart p s base
  have ready := (prepare_action entry).2
  have scratch : Discv5.Action.RISCV64.argScratch a = Discv5.Action.RISCV64.argScratch s := by
    unfold Discv5.Action.RISCV64.argScratch
    rw [ready.scratch]
    rfl
  have scratchField : Discv5.Action.RISCV64.scratchField a = Discv5.Action.RISCV64.scratchField s :=
    congrArg (· + 16#64) scratch
  have scratchValid : (Discv5.Action.RISCV64.scratchLoan s).Valid := by
    have bound := entry.contextValid
    change (Discv5.Action.RISCV64.argScratch s + 16#64).toNat + 8 ≤ 2^64
    rw [BitVec.toNat_add]
    change ((Discv5.Action.RISCV64.argScratch s).toNat + 16) % 2^64 + 8 ≤ 2^64
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have buffer : Discv5.Action.RISCV64.buffer p a = Discv5.Action.RISCV64.buffer p s := by
    unfold Discv5.Action.RISCV64.buffer Discv5.Action.RISCV64.readWord
    rw [scratchField]
    apply mappedBytes_congr_at
    have span := Discv5.Action.RISCV64.region_span scratchValid (off := 0) (n := 8)
      (by change 0 + 8 ≤ 8; decide)
    intro j hj
    apply action_readonly entry
    exact .inr (.inl (by simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using span j hj))
  have bufferValid : (Discv5.Action.RISCV64.bufferLoan p s).Valid := by
    unfold Discv5.Action.RISCV64.bufferLoan
    rw [entry.capacityHeader]
    exact entry.bufferValid
  have capacity : Discv5.Action.RISCV64.capacity p a = Discv5.Action.RISCV64.capacity p s := by
    unfold Discv5.Action.RISCV64.capacity Discv5.Action.RISCV64.readWord
    rw [buffer]
    apply congrArg (BitVec.toNat (w := 64))
    apply mappedBytes_congr_at
    have fit := entry.usedFits
    have enough : 0 + 8 ≤ (Discv5.Action.RISCV64.bufferLoan p s).size := by
      change 24 + Discv5.Action.RISCV64.used p s ≤ actual at fit
      change 0 + 8 ≤ Discv5.Action.RISCV64.capacity p s
      rw [entry.capacityHeader]
      omega
    have span := Discv5.Action.RISCV64.region_span bufferValid enough
    intro j hj
    apply action_buffer_byte entry
    simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using span j hj
  refine ⟨scratch, buffer, capacity, ?_⟩
  unfold Discv5.Action.RISCV64.used Discv5.Action.RISCV64.countField Discv5.Action.RISCV64.readWord
  rw [buffer]
  apply congrArg (BitVec.toNat (w := 64))
  apply mappedBytes_congr_at
  have fit := entry.usedFits
  have enough : 16 + 8 ≤ (Discv5.Action.RISCV64.bufferLoan p s).size := by
    change 24 + Discv5.Action.RISCV64.used p s ≤ actual at fit
    change 24 ≤ Discv5.Action.RISCV64.capacity p s
    rw [entry.capacityHeader]
    omega
  have span := Discv5.Action.RISCV64.region_span bufferValid enough
  intro j hj
  exact action_buffer_byte entry (span j hj)

end Discv5.EmitRecord.RISCV64
