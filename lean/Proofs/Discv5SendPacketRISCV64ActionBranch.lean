import Proofs.Discv5SendPacketRISCV64Slices

namespace Discv5.SendPacket.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement put_replace)

set_option maxRecDepth 4096

theorem nonzero_action_output {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (fits : Fits p s) : (outputRegion p s).base ≠ 0#64 := by
  have valid := entry.bufferValid
  have fit := Discv5.Action.RISCV64.allocation_fits (action_entry entry) (action_fits entry fits)
  have values := action_memory_values entry
  rw [values.used, values.capacity, (original_action_values entry).1, entry.capacityHeader] at fit
  change (Discv5.Action.RISCV64.buffer p s).toNat + actual ≤ 2^64 at valid
  change 24 + Discv5.Action.RISCV64.used p s + length (packetLength p s) ≤ actual at fit
  have positive := rounded_ge (packetLength p s)
  change 56 + packetLength p s ≤ length (packetLength p s) at positive
  intro zero
  have impossible := congrArg (BitVec.toNat (w := 64)) zero
  change (Discv5.Action.RISCV64.buffer p s + BitVec.ofNat 64 (24 + Discv5.Action.RISCV64.used p s)).toNat = 0 at impossible
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at impossible
  omega

def afterBranch (base : Address) (t : Machine) (resume : Fin 50) : Machine :=
  put (put t .nextPC (sitePC base resume)) .PC (sitePC base resume)

theorem output_branch {p : Placement} {s t : Machine} {actual : Nat} {base out : Address}
    (entry : Entry p actual s base) (frame : Frame p s t) (pc : t.regs.get? .PC = some (sitePC base 24))
    (output : t.regs.get? .x10 = some out) :
    let resume : Fin 50 := if out = 0#64 then 35 else 25
    BodyReplay base (link s) t [event base 24] (afterBranch base t resume) ∧ Frame p s (afterBranch base t resume) := by
  let ready := prepared base 24 t
  have readyFrame := frame.put .nextPC (fallPC base 24) (by decide)
  have outR : Gpr.x10.read ready = some out :=
    (read_put_other _ .nextPC .x10 _ (by decide)).trans output
  have pcR : ready.regs.get? .PC = some (sitePC base 24) :=
    (read_put_other _ .nextPC .PC _ (by decide)).trans pc
  have aligned : Sail.BitVec.access (sitePC base 35) 0 = 0#1 := by
    have valid := entry.callerValid
    have align := entry.alignment
    change base.toNat + 124 ≤ 2^64 at valid
    apply halfword_aligned_of_toNat
    change (base + 94#64).toNat % 2 = 0
    rw [BitVec.toNat_add]
    change ((base.toNat + 94) % 2^64) % 2 = 0
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64), Nat.add_mod]
    have even : base.toNat % 2 = 0 := by omega
    rw [even]
  have target : sitePC base 24 + 36#64 = sitePC base 35 := by
    change base + 58#64 + 36#64 = base + 94#64
    rw [BitVec.add_assoc]
    rfl
  have fall : fallPC base 24 = sitePC base 25 := by
    change base + 58#64 + 2#64 = base + 60#64
    rw [BitVec.add_assoc]
    rfl
  have read : (rX_bits (.Regidx 10#5)).run ready = .ok out ready := Gpr.run_read ready .x10 out outR
  have effect : (executeScalar (siteAt 24).scalar).run ready =
      .ok (.Retire_Success ()) (put t .nextPC (sitePC base (if out = 0#64 then 35 else 25))) := by
    change (execute_BTYPE 36 (.Regidx 0) (.Regidx 10) .BEQ).run ready = _
    simp only [execute_BTYPE, run_bind, run_pure]
    erw [read]
    dsimp only
    erw [show (rX_bits (.Regidx 0#5)).run ready = .ok (0#64) ready from rfl]
    dsimp only
    by_cases hit : out = 0#64
    · rw [if_pos hit]
      have comparison : (out == 0#64) = true := by simp only [hit, beq_self_eq_true]
      rw [if_pos comparison]
      simp only [run_bind]
      erw [run_read ready .PC _ pcR]
      dsimp only
      change (jump_to (sitePC base 24 + 36#64)).run ready = _
      rw [target, permit_jump ready _ aligned (entry.platform.profile ready readyFrame.stable.1).1]
      dsimp only [ready, prepared]
      rw [put_replace]
    · rw [if_neg hit]
      have comparison : ¬(out == 0#64) = true := fun eq => hit (beq_iff_eq.mp eq)
      rw [if_neg comparison]
      change EStateM.Result.ok (ExecutionResult.Retire_Success ()) (put t .nextPC (fallPC base 24)) = _
      rw [fall]
  have step := step_with_entry entry frame (site_mem 24) pc effect (read_put _ _ _)
  have observedEvent : observed t (sitePC base 24) (siteAt 24) = event base 24 := rfl
  change BodyReplay base (link s) t [observed t (sitePC base 24) (siteAt 24)] _ at step
  rw [observedEvent] at step
  exact ⟨step, (frame.put .nextPC _ rfl).put .PC _ rfl⟩

end Discv5.SendPacket.RISCV64
