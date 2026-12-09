import Proofs.Discv5EntrySetRISCV64ReturnNoWrite

namespace Discv5.EntrySet.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

theorem restore_data_granted {p : Placement} {s start : Machine} {base : Address}
    (entry : Entry p s base) (stackReg : start.regs.get? .x2 = some (stack s).base)
    (n : Nat) (fit : n < 13) :
    DataGranted p s (observation (restored s start base n) base ⟨77+n, by omega⟩) := by
  let index : SiteIndex := ⟨77+n, by omega⟩
  obtain ⟨_, _, opcode⟩ := restore_opcode n fit index rfl
  have known : (restored s start base n).regs.get? .x2 = some (stack s).base :=
    (restored_keep s start base n .x2 (.inl rfl)).trans stackReg
  have sign : (BitVec.ofNat 12 (8 * n)).signExtend 64 = BitVec.ofNat 64 (8 * n) := by
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
    | _ + 13 => omega
  change DataGranted p s (observation (restored s start base n) base index)
  unfold DataGranted observation observe
  rw [opcode]
  simp only
  constructor
  · intro a w hit i fits
    simp only [baseRegister, known, Option.getD_some, sign, Option.some.injEq, Prod.mk.injEq] at hit
    rcases hit with ⟨rfl, rfl⟩
    have span := (spill_slot entry n fit).1 i fits
    have own : Readable s ((stack s).base + BitVec.ofNat 64 (8 * n) + BitVec.ofNat 64 i) := ⟨stack s,by simp [readRegions],span⟩
    exact ⟨own, (entry.platform.readGrant _ own).1⟩
  · intro a w impossible
    contradiction

theorem restores_granted {p : Placement} {s start : Machine} {base : Address}
    (entry : Entry p s base) (frame : Frame p s start) (pc : start.regs.get? .PC = some (restorePC base 0))
    (stackReg : start.regs.get? .x2 = some (stack s).base) (spilled : SpillIntact p s start)
    (n : Nat) (fit : n ≤ 13) :
    ∃ trace, Replay base (link s) start trace (restored s start base n) ∧ trace.length = n ∧
      ∀ e ∈ trace, DataGranted p s e := by
  induction n with
  | zero => exact ⟨[], .done _, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨trace, first, length, grant⟩ := ih (by omega)
    refine ⟨_, first.append (restore_one entry frame pc stackReg spilled n (by omega)), ?_, ?_⟩
    · simp [List.length_append, length]
    · intro e included
      rcases List.mem_append.mp included with earlier | last
      · exact grant e earlier
      · simp only [List.mem_singleton] at last
        subst e
        exact restore_data_granted entry stackReg n (by omega)



end Discv5.EntrySet.RISCV64
