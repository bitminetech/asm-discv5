import ImportedProofs.Secp256k1PointAdd.ARM64.Functional

namespace Discv5.Imported.Secp256k1PointAdd.ARM64

open Secp256k1PointDouble (Point FieldElement prime montgomeryPoint montgomeryDecode
  prime_positive prime_le_radix residue_reduced b3_reduced b3_decodes montgomery_residue Valid)

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

theorem Returned.nonvolatile {s t : Arm64.State} (h : Returned s t) :
    nonvolatile t = nonvolatile s := by
  funext i
  obtain ⟨i, hi⟩ := i
  interval_cases i
  · exact h.platform.regs 18#5 rfl
  · exact h.registers 2
  · exact h.registers 3
  · exact h.registers 4
  · exact h.registers 5
  · exact h.registers 6
  · exact h.registers 7
  · exact h.registers 8
  · exact h.registers 9
  · exact h.registers 10
  · exact h.registers 11
  · exact h.registers 0
  · exact h.registers 1

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem image_bytes (base : Word) (i : Image) :
    (images base i).code.length = (codeRegion base i).bytes := by
  cases i with
  | wrapper => change (images 0 .wrapper).code.length = 952; decide +kernel
  | child op => cases op <;> rfl

theorem image_base (base : Word) (i : Image) :
    (images base i).base = (codeRegion base i).base := by
  cases i with
  | wrapper => rfl
  | child op => cases op <;> rfl

theorem fetch_inside {base pc : Word} {i : Image} {ins : Arm64.Instr}
    (valid : (codeRegion base i).Valid) (fetched : (images base i).fetch pc = some ins) :
    (codeRegion base i).Contains pc := by
  let off := (pc - (images base i).base).toNat
  have inside : off < (images base i).code.length := by
    by_contra outside
    have dropped : (images base i).code.drop off = [] :=
      List.drop_eq_nil_of_le (Nat.le_of_not_gt outside)
    unfold Arm64.Program.fetch Arm64.Program.readWordOff at fetched
    change (if ((images base i).externAt? pc).isSome then none else
      (if off % 4 ≠ 0 then none else match (images base i).code.drop off with
        | b0 :: b1 :: b2 :: b3 :: _ => some (b3 ++ b2 ++ b1 ++ b0)
        | _ => none).bind Arm64.decode) = some ins at fetched
    rw [dropped] at fetched
    split at fetched
    · contradiction
    · split at fetched <;> contradiction
  rw [image_bytes] at inside
  have restore : (codeRegion base i).base + BitVec.ofNat 64 off = pc := by
    rw [← image_base]
    change (images base i).base + BitVec.ofNat 64 (pc - (images base i).base).toNat = pc
    rw [BitVec.ofNat_toNat]
    bv_omega
  rw [← restore]
  exact caller_region_contains_offset _ valid off inside

theorem trace_before_return {base continuation : Word} {s t : Arm64.State}
    {obs : List InstructionObservation} (run : LinkedExecution (images base) s obs t)
    (valid : ∀ i, (codeRegion base i).Valid)
    (outside : ∀ i, ¬ (codeRegion base i).Contains continuation) :
    ∀ e ∈ obs, e.pc ≠ continuation := by
  induction run with
  | nil => simp
  | @step before _ _ i _ _ _ site _ _ ih =>
    intro e member
    rcases List.mem_cons.mp member with rfl | tail
    · intro hit
      change before.pc = continuation at hit
      exact outside i (hit ▸ fetch_inside (valid i) site)
    · exact ih _ tail

theorem Output.sameDestination {base : Word} {inv : Invocation base} {s t : Arm64.State}
    (h : Output inv s) (cells : ∀ p, (destination inv.cpu).Contains p → s.mem.cells p = t.mem.cells p) :
    Output inv t := by
  have limb (off : Nat) (fit : off + 32 ≤ (destination inv.cpu).bytes) :=
    congrArg Words.value (read_limbs_eq (destination inv.cpu) inv.outputValid off fit cells)
  have hx : ValueAt s.mem (destination inv.cpu).base = ValueAt t.mem (destination inv.cpu).base := by
    have eq := limb 0 (by change 0 + 32 ≤ 96; decide)
    change ValueAt s.mem ((destination inv.cpu).base + 0#64) = ValueAt t.mem ((destination inv.cpu).base + 0#64) at eq
    rwa [BitVec.add_zero] at eq
  have hy : ValueAt s.mem ((destination inv.cpu).base + 32#64) =
      ValueAt t.mem ((destination inv.cpu).base + 32#64) := limb 32 (by change 32 + 32 ≤ 96; decide)
  have hz : ValueAt s.mem ((destination inv.cpu).base + 64#64) =
      ValueAt t.mem ((destination inv.cpu).base + 64#64) := limb 64 (by change 64 + 32 ≤ 96; decide)
  refine ⟨?_, hx ▸ h.reducedX, hy ▸ h.reducedY, hz ▸ h.reducedZ⟩
  unfold outputPoint pointAt
  rw [← hx, ← hy, ← hz]
  exact h.value

theorem execute_scheduled {base : Word} (inv : Invocation base)
    (env : BorrowEnvironment (scopeAt base inv.cpu) (fun _ => True)) (tick : Nat) :
    ∃ trace serial actual,
      SerialEffect inv trace serial ∧
      Crypto.ARM64.Linked.LinkedSchedule (images base) env tick inv.cpu trace actual ∧
      CPUProjection serial = CPUProjection actual ∧ Output inv actual ∧
      (∀ e ∈ trace, e.pc ≠ inv.cpu.readReg64 .lr) ∧ actual.pc = inv.cpu.readReg64 .lr ∧
      (∀ e ∈ trace, CallAccess (scopeAt base inv.cpu) (observedAccessEvent e)) := by
  obtain ⟨trace, serial, checked⟩ := execute_serial inv
  obtain ⟨actual, scheduled, cpu, memory⟩ := checked.run.scheduled env inv.permissions tick inv.cpu rfl (fun _ _ => rfl)
  have finalPc : serial.pc = actual.pc := congrArg Arm64.State.pc cpu |>.trans (rfl : (CPUProjection actual).pc = actual.pc)
  exact ⟨trace, serial, actual, checked, scheduled, cpu,
    checked.output.sameDestination (fun p hp => memory p (Or.inr (Or.inr hp))),
    trace_before_return checked.run inv.codeValid inv.returnOutside,
    finalPc.symm.trans checked.returned.pc, checked.run.borrowed_accesses inv.permissions⟩

end Discv5.Imported.Secp256k1PointAdd.ARM64
