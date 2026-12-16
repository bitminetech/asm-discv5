import Requirements.Discv5CandidateInsertRISCV64
import Proofs.Discv5NodesRecordRISCV64ScanLoop
import Proofs.Discv5ENREndpointRISCV64Contract
import Proofs.Discv5CandidateInsertRISCV64ClosedSafety

namespace Discv5.NodesRecord.RISCV64
open LeanRV64D Discv5.Baseline
open Discv5.LoadBE.RISCV64 (Machine)

set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

open Discv5.ENREndpoint.RISCV64 in
theorem endpoint_temps {place : ENREndpoint.RISCV64.Placement} {s u : Machine} {events}
    (entry : ENREndpoint.RISCV64.Entry place s) (done : ENREndpoint.RISCV64.Completed s u events)
    (ready : Available s) : Available u := by
  obtain ⟨rf, known⟩ := entry.fullRegs
  have zero : rf .zero = 0#64 := (Option.some.inj (known .zero)).symm
  have pointer : rf .a0 = ENREndpoint.RISCV64.source s := by
    have r : s.regs.get? .x10 = some (rf .a0) := known .a0
    simp [ENREndpoint.RISCV64.source, r]
  have target : rf .a1 = ENREndpoint.RISCV64.destination s := by
    have r : s.regs.get? .x11 = some (rf .a1) := known .a1
    simp [ENREndpoint.RISCV64.destination, r]
  have linkEq : rf .ra = ENREndpoint.RISCV64.link s := by
    have r : s.regs.get? .x1 = some (rf .ra) := known .ra
    simp [ENREndpoint.RISCV64.link, r]
  have result := eval_expected place.mapping rf zero
  have rewritten : (ENREndpoint.RISCV64.eval place.mapping 32 0 rf).map summary =
      some ((ENREndpoint.reference (ENREndpoint.RISCV64.fields place.mapping (ENREndpoint.RISCV64.source s))).1, programEvents place s) := by
    rw [result]
    unfold programEvents
    rw [pointer, target]
  obtain ⟨out, evaluation, reported⟩ := Option.map_eq_some_iff.mp rewritten
  have records : out.events = programEvents place s := (Prod.mk.inj reported).2
  have atStart : s.regs.get? .PC = some (ENREndpoint.RISCV64.sitePC (ENREndpoint.RISCV64.pc s) 0) := by
    change s.regs.get? .PC = some (ENREndpoint.RISCV64.pc s + 0#64)
    rw [BitVec.add_zero]
    exact entry.initialPC
  have grants : ∀ e ∈ out.events, ReadGranted (ENREndpoint.RISCV64.source s) e.read ∧ WriteGranted (ENREndpoint.RISCV64.destination s) e.write := by
    rw [records]
    exact fun _ listed => expected_granted entry listed
  obtain ⟨t, script, returned, agreed, kept, memory⟩ :=
    eval_replay entry.environment 32 0 rf s out evaluation (ENREndpoint.RISCV64.Stable.refl _ _ _ _) known atStart linkEq grants
  have eq := (done.1.unique script.replay done.2 returned).1
  rw [eq]
  have a3 : t.regs.get? .x13 = some (out.registers .a3) := agreed .a3
  have a4 : t.regs.get? .x14 = some (out.registers .a4) := agreed .a4
  unfold Available spare at ready ⊢
  rw [a3,a4,kept.registers .x8 rfl,
    kept.registers .x9 rfl,
    kept.registers .x21 rfl,
    kept.registers .x22 rfl,
    kept.registers .x23 rfl,
    kept.registers .x24 rfl,
    kept.registers .x25 rfl,
    kept.registers .x27 rfl]
  simp only [List.mem_cons,not_or] at ready ⊢
  exact ⟨by simp,by simp,ready.2.2⟩

theorem insert_spare {s t : Machine} {p : Bucket.RISCV64.Placement} {base : Address} {events}
    (entry : CandidateInsert.RISCV64.Entry p s base)
    (done : CandidateInsert.RISCV64.Completed base s t events) : spare t = spare s := by
  obtain ⟨frame,_,saved,_⟩ := CandidateInsert.RISCV64.checked_reference_universal entry done.1 done.2
  exact spare_abi frame.a3 frame.a4 saved

end Discv5.NodesRecord.RISCV64
