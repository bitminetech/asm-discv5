import Proofs.Discv5SendPacketRISCV64ActionCall

namespace Discv5.SendPacket.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view stackPointer)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 850000

abbrev Fits (p : Placement) (s : Machine) : Prop := length (packetLength p s) ≤ Discv5.Action.RISCV64.available p s

def reservation (p : Placement) (s : Machine) : Action.Reservation :=
  ⟨Action.bufferHeader + Discv5.Action.RISCV64.used p s, length (packetLength p s),
    Discv5.Action.RISCV64.used p s + length (packetLength p s), kind⟩

theorem original_action_values {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) : Discv5.Action.RISCV64.size (actionStart p s base) = length (packetLength p s) ∧
      Discv5.Action.RISCV64.argKind (actionStart p s base) = kind := by
  have ready := (prepare_action entry).2
  constructor
  · unfold Discv5.Action.RISCV64.size Discv5.Action.RISCV64.argSize
    rw [ready.size, Option.getD_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have small := entry.cacheLimit
    unfold length dataOffset
    omega
  · unfold Discv5.Action.RISCV64.argKind
    rw [ready.kind]
    rfl

theorem action_output_layout {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) :
    Discv5.Action.RISCV64.outputRegion p (actionStart p s base) = outputRegion p s ∧
    Discv5.Action.RISCV64.countField p (actionStart p s base) = (countRegion p s).base := by
  have values := action_memory_values entry
  refine ⟨?_, ?_⟩
  · unfold Discv5.Action.RISCV64.outputRegion outputRegion Discv5.Action.RISCV64.output
    rw [values.buffer, values.used, (original_action_values entry).1]
  · unfold countRegion Discv5.Action.RISCV64.countField
    rw [values.buffer]

theorem action_fits {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (fits : Fits p s) :
    Discv5.Action.RISCV64.size (actionStart p s base) ≤ Discv5.Action.RISCV64.available p (actionStart p s base) := by
  have values := action_memory_values entry
  unfold Discv5.Action.RISCV64.available
  rw [values.capacity, values.used, (original_action_values entry).1]
  exact fits

theorem action_output_grant {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (fits : Fits p s) :
    Span (Discv5.Action.RISCV64.bufferLoan p s) (outputRegion p s).base (length (packetLength p s)) ∧
      (outputRegion p s).Valid ∧ (outputRegion p s).base.toNat % 8 = 0 := by
  let a := actionStart p s base
  have values := action_memory_values entry
  have child := action_entry entry
  have enough := action_fits entry fits
  have region := (action_output_layout entry).1
  have loan : Discv5.Action.RISCV64.bufferLoan p a = Discv5.Action.RISCV64.bufferLoan p s := by
    unfold Discv5.Action.RISCV64.bufferLoan
    rw [values.buffer, values.capacity]
  have span := Discv5.Action.RISCV64.output_span child enough
  have valid := Discv5.Action.RISCV64.output_valid child enough
  have aligned := Discv5.Action.RISCV64.output_align child enough
  change Span (Discv5.Action.RISCV64.bufferLoan p a) (Discv5.Action.RISCV64.outputRegion p a).base
    (Discv5.Action.RISCV64.outputRegion p a).size at span
  change (Discv5.Action.RISCV64.outputRegion p a).base.toNat % 8 = 0 at aligned
  rw [loan, region] at span
  rw [region] at valid aligned
  exact ⟨span, valid, aligned⟩

theorem action_invocation_result {p : Placement} {s t : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (returned : ActionReturned p s t base) :
    if Fits p s then
      t.regs.get? .x10 = some (outputRegion p s).base ∧
      mappedBytes (view p t) (countRegion p s).base 8 = BitVec.ofNat 64 (reservation p s).usedAfter ∧
      (∀ i < length (packetLength p s), (view p t).byteAt ((outputRegion p s).base + BitVec.ofNat 64 i) = (reservation p s).byte i) ∧
      (∀ phys, ¬(∃ a, (nestedStack s).Contains a ∧ p.physical a = phys) →
        ¬outputPhysical p s phys → t.mem[phys.toNat]? = (actionStart p s base).mem[phys.toNat]?)
    else t.regs.get? .x10 = some 0 ∧
      (∀ phys, ¬(∃ a, (nestedStack s).Contains a ∧ p.physical a = phys) →
        t.mem[phys.toNat]? = (actionStart p s base).mem[phys.toNat]?) := by
  classical
  let a := actionStart p s base
  have ready := (prepare_action entry).2
  have values := action_memory_values entry
  obtain ⟨size, kindReg⟩ := original_action_values entry
  obtain ⟨region, count⟩ := action_output_layout entry
  have out : Discv5.Action.RISCV64.output p a = (outputRegion p s).base := congrArg Region.base region
  have result := returned.result
  unfold Discv5.Action.RISCV64.Result at result
  rw [size, kindReg, values.capacity, values.used] at result
  by_cases fits : Fits p s
  · rw [if_pos fits]
    rw [Action.reference_fits fits] at result
    unfold Discv5.Action.RISCV64.OwnStack Discv5.Action.RISCV64.Published at result
    rw [action_stack ready, region, count, out] at result
    obtain ⟨point, reserve, cleared, outside⟩ := result
    refine ⟨point, reserve, cleared, ?_⟩
    intro phys stack buffer
    exact outside phys stack (fun ⟨v, owns, eq⟩ => buffer ⟨v, owns.elim Or.inr Or.inl, eq⟩)
  · have short := Nat.lt_of_not_ge fits
    rw [if_neg fits]
    rw [Action.reference_short short] at result
    unfold Discv5.Action.RISCV64.OwnStack at result
    rwa [action_stack ready] at result

private theorem span_contains {range loan : Region} {addr : Address}
    (span : Span loan range.base range.size) (inside : range.Contains addr) : loan.Contains addr := by
  let offset := addr.toNat - range.base.toNat
  change range.base.toNat ≤ addr.toNat ∧ addr.toNat < range.base.toNat + range.size at inside
  have fit : offset < range.size := by dsimp only [offset]; omega
  have exactAddress : range.base + BitVec.ofNat 64 offset = addr := by
    have bounded := addr.isLt
    have noWrap : range.base.toNat + offset = addr.toNat := by dsimp only [offset]; omega
    have small : offset < 2^64 := by omega
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, noWrap, Nat.mod_eq_of_lt bounded]
  exact exactAddress ▸ span offset fit

theorem action_in_buffer {p : Placement} {s : Machine} {actual : Nat} {base a : Address}
    (entry : Entry p actual s base) (fits : Fits p s)
    (owned : (outputRegion p s).Contains a ∨ (countRegion p s).Contains a) :
    (Discv5.Action.RISCV64.bufferLoan p s).Contains a := by
  have values := action_memory_values entry
  have count := Discv5.Action.RISCV64.count_span (action_entry entry)
  rw [(action_output_layout entry).2] at count
  simp only [Discv5.Action.RISCV64.bufferLoan, values.buffer, values.capacity] at count
  exact owned.elim (span_contains (range := outputRegion p s) (action_output_grant entry fits).1)
    (span_contains (range := countRegion p s) count)

theorem action_frame {p : Placement} {s t : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (returned : ActionReturned p s t base) : Frame p s t := by
  refine ⟨returned.stable, ?_, returned.present⟩
  intro phys outside
  have stackOut : ¬(∃ a, (nestedStack s).Contains a ∧ p.physical a = phys) :=
    fun ⟨a, own, eq⟩ => outside ⟨a, .inl (.inr own), eq.symm⟩
  have old := action_memory entry (phys := phys)
    (fun a own equal => outside ⟨a, .inl (.inl own), equal.symm⟩)
  have call := action_invocation_result entry returned
  by_cases fits : Fits p s
  · rw [if_pos fits] at call
    have outsideOutput : ¬ outputPhysical p s phys := fun ⟨a, owned, eq⟩ =>
      outside ⟨a, .inr (action_in_buffer entry fits owned), eq.symm⟩
    exact (call.2.2.2 phys stackOut outsideOutput).trans old
  · rw [if_neg fits] at call
    exact (call.2 phys stackOut).trans old

end Discv5.SendPacket.RISCV64
