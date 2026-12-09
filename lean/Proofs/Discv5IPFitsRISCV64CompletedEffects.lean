import Proofs.Discv5IPFitsRISCV64TraceTransfer

namespace Discv5.IPFits.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)

theorem completed_effects {p : Placement} {s t : Machine} {base : Address} {trace : List Event}
    (entry : Entry p s base) (run : Replay base (returnPC s) s trace t)
    (returned : t.regs.get? .PC = some (returnPC s)) :
    t.regs.get? .x10 = some (result p s) ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
    (∀ i < 13, savedGpr t i = savedGpr s i) ∧
    (∀ physical, ¬ OwnsPhysical p s physical → t.mem[physical.toNat]? = s.mem[physical.toNat]?) ∧
    (∀ addr, InputData p s addr → (view p t).byteAt addr = (view p s).byteAt addr) ∧
    (∀ addr, InputCode base addr → (view p t).byteAt addr = (view p s).byteAt addr) ∧
    t.tags = s.tags ∧ t.sailOutput = s.sailOutput ∧ t.cycleCount = s.cycleCount ∧
    t.choiceState = s.choiceState := by
  obtain ⟨frame, result, sp, saved⟩ := completed_exact entry run returned
  exact ⟨result, sp, saved, frame.outside, fun _ inside => input_unchanged entry frame inside,
    fun _ inside => code_unchanged entry frame inside, frame.stable.1.tags, frame.stable.1.effects,
    frame.stable.1.cycles, frame.stable.1.nondeterminism⟩

theorem completed_preserves_peer_owned_bytes {p q : Placement} {s t peer : Machine} {base : Address} {trace : List Event}
    (entry : Entry p s base) (run : Replay base (returnPC s) s trace t)
    (returned : t.regs.get? .PC = some (returnPC s))
    (apart : ∀ physical, OwnsPhysical q peer physical → ¬ OwnsPhysical p s physical) :
    ∀ physical, OwnsPhysical q peer physical → t.mem[physical.toNat]? = s.mem[physical.toNat]? := by
  intro physical owned
  exact (completed_exact entry run returned).1.outside physical (apart physical owned)

end Discv5.IPFits.RISCV64
