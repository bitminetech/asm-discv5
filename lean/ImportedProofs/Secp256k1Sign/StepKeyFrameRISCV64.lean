import ImportedProofs.Secp256k1Sign.StepOwnedRISCV64
import ImportedProofs.Secp256k1Sign.StepRetainRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

open RecordBuild.Change (window)
open OwnedKey.RISCV64 (Entry Completed OwnedPhysical)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.Reseed.RISCV64 (VirtualState TranslatedMemory)

theorem key_frame (l : LinkLayout) (base : Word) (s u : CPU) (n : Nat)
    {layout : TranslatedMemory} {m out : RegisterMachine}
    (before : VirtualState layout m (entryState l .ownedKey base s))
    (after : VirtualState layout out u) {p : Placement}
    (entry : Entry p m (base + relative l .ownedKey)) {trace : List OwnedKey.RISCV64.Access}
    (done : Completed (base + relative l .ownedKey) m out trace)
    (region : ∀ i < n, let a := s.reg 22 + BitVec.ofNat 64 i
      layout.observed a ∧ ¬OwnedPhysical p m (layout.backing a)) :
    Retained s u n := by
  have equal := _root_.RISCV64.discv5_owned_key.equal
  have abi := equal.abi _ _ _ _ _ entry done
  have outside := (equal.memorySafety _ _ _ _ _ entry done).2
  refine ⟨?_,?_,?_,fun i hi => ?_⟩
  · have k := abi.2.2.1 7 (by decide)
    have a := before.regs.gprs 22
    have b := after.regs.gprs 22
    rw [show readGpr m 22 = (m.regs.get? .x22).map id from rfl,Option.map_id] at a
    rw [show readGpr out 22 = (out.regs.get? .x22).map id from rfl,Option.map_id] at b
    have eq := Option.some.inj (b.symm.trans (k.trans a))
    simpa [entryState,CPU.reg,CPU.put] using eq
  · have k := abi.2.2.1 8 (by decide)
    have a := before.regs.gprs 23
    have b := after.regs.gprs 23
    rw [show readGpr m 23 = (m.regs.get? .x23).map id from rfl,Option.map_id] at a
    rw [show readGpr out 23 = (out.regs.get? .x23).map id from rfl,Option.map_id] at b
    have eq := Option.some.inj (b.symm.trans (k.trans a))
    simpa [entryState,CPU.reg,CPU.put] using eq
  · have k := abi.2.2.1 9 (by decide)
    have a := before.regs.gprs 24
    have b := after.regs.gprs 24
    rw [show readGpr m 24 = (m.regs.get? .x24).map id from rfl,Option.map_id] at a
    rw [show readGpr out 24 = (out.regs.get? .x24).map id from rfl,Option.map_id] at b
    have eq := Option.some.inj (b.symm.trans (k.trans a))
    simpa [entryState,CPU.reg,CPU.put] using eq
  · obtain ⟨seen,apart⟩ := region i hi
    unfold window
    rw [← after.ram _ seen,outside _ apart,before.ram _ seen]
    simp [entryState,CPU.put]

end Discv5.Step.RISCV64
