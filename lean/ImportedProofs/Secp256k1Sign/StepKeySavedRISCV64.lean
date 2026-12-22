import ImportedProofs.Secp256k1Sign.StepKeyRunRISCV64
import ImportedProofs.Secp256k1Sign.StepScanFrameRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

variable {P : Word → Prop} {l : LinkLayout} {base : Word} {s u : CPU} {n : Nat}

theorem KeyRun.saved {p : Discv5.Bucket.RISCV64.Placement} {layout : Discv5.Reseed.RISCV64.TranslatedMemory}
    {m out : RegisterMachine} {trace : List OwnedKey.RISCV64.Access}
    (h : KeyRun l base s u n p layout m out trace)
    (sep : ∀ a, P a → layout.observed a ∧ ¬OwnedKey.RISCV64.OwnedPhysical p m (layout.backing a)) :
    ScanFrame P s u := by
  have equal := _root_.RISCV64.discv5_owned_key.equal
  have abi := equal.abi _ _ _ _ _ h.entry h.done
  have outside := (equal.memorySafety _ _ _ _ _ h.entry h.done).2
  refine ⟨?_,?_,?_,?_,?_,?_,?_,fun a ha => ?_⟩
  · have k := abi.2.1
    have a := h.before.regs.gprs 2
    have b := h.after.regs.gprs 2
    rw [show readGpr m 2 = (m.regs.get? .x2).map id from rfl,Option.map_id] at a
    rw [show readGpr out 2 = (out.regs.get? .x2).map id from rfl,Option.map_id] at b
    have eq := Option.some.inj (b.symm.trans (k.trans a))
    simpa [entryState,CPU.reg,CPU.put] using eq
  · have k := abi.2.2.1 2 (by decide)
    have a := h.before.regs.gprs 9
    have b := h.after.regs.gprs 9
    rw [show readGpr m 9 = (m.regs.get? .x9).map id from rfl,Option.map_id] at a
    rw [show readGpr out 9 = (out.regs.get? .x9).map id from rfl,Option.map_id] at b
    have eq := Option.some.inj (b.symm.trans (k.trans a))
    simpa [entryState,CPU.reg,CPU.put] using eq
  · have k := abi.2.2.1 3 (by decide)
    have a := h.before.regs.gprs 18
    have b := h.after.regs.gprs 18
    rw [show readGpr m 18 = (m.regs.get? .x18).map id from rfl,Option.map_id] at a
    rw [show readGpr out 18 = (out.regs.get? .x18).map id from rfl,Option.map_id] at b
    have eq := Option.some.inj (b.symm.trans (k.trans a))
    simpa [entryState,CPU.reg,CPU.put] using eq
  · have k := abi.2.2.1 4 (by decide)
    have a := h.before.regs.gprs 19
    have b := h.after.regs.gprs 19
    rw [show readGpr m 19 = (m.regs.get? .x19).map id from rfl,Option.map_id] at a
    rw [show readGpr out 19 = (out.regs.get? .x19).map id from rfl,Option.map_id] at b
    have eq := Option.some.inj (b.symm.trans (k.trans a))
    simpa [entryState,CPU.reg,CPU.put] using eq
  · have k := abi.2.2.1 5 (by decide)
    have a := h.before.regs.gprs 20
    have b := h.after.regs.gprs 20
    rw [show readGpr m 20 = (m.regs.get? .x20).map id from rfl,Option.map_id] at a
    rw [show readGpr out 20 = (out.regs.get? .x20).map id from rfl,Option.map_id] at b
    have eq := Option.some.inj (b.symm.trans (k.trans a))
    simpa [entryState,CPU.reg,CPU.put] using eq
  · have k := abi.2.2.1 6 (by decide)
    have a := h.before.regs.gprs 21
    have b := h.after.regs.gprs 21
    rw [show readGpr m 21 = (m.regs.get? .x21).map id from rfl,Option.map_id] at a
    rw [show readGpr out 21 = (out.regs.get? .x21).map id from rfl,Option.map_id] at b
    have eq := Option.some.inj (b.symm.trans (k.trans a))
    simpa [entryState,CPU.reg,CPU.put] using eq
  · have k := abi.2.2.1 8 (by decide)
    have a := h.before.regs.gprs 23
    have b := h.after.regs.gprs 23
    rw [show readGpr m 23 = (m.regs.get? .x23).map id from rfl,Option.map_id] at a
    rw [show readGpr out 23 = (out.regs.get? .x23).map id from rfl,Option.map_id] at b
    have eq := Option.some.inj (b.symm.trans (k.trans a))
    simpa [entryState,CPU.reg,CPU.put] using eq
  · obtain ⟨seen,apart⟩ := sep a ha
    rw [← h.after.ram _ seen,outside _ apart,h.before.ram _ seen]
    simp [entryState,CPU.put]

theorem KeyRun.resumed {p : Discv5.Bucket.RISCV64.Placement} {layout : Discv5.Reseed.RISCV64.TranslatedMemory}
    {m out : RegisterMachine} {trace : List OwnedKey.RISCV64.Access}
    (h : KeyRun l base s u n p layout m out trace)
    (sep : ∀ a, P a → layout.observed a ∧ ¬OwnedKey.RISCV64.OwnedPhysical p m (layout.backing a)) (pc : s.pc = base+300) : ScanFrame P s (keyResume u) := by
  have link := h.before.regs.gprs 1
  rw [show readGpr m 1 = (m.regs.get? .x1).map id from rfl,Option.map_id] at link
  have ret : (entryState l .ownedKey base s).reg 1 = base + 304 := by
    simp [entryState,CPU.reg,CPU.put,CPU.advance,pc,BitVec.add_assoc]
  rw [ret,h.entry.linkReg] at link
  have back : u.pc = base + 304 :=
    (Option.some.inj (h.after.regs.pc.symm.trans h.done.2)).trans (Option.some.inj link)
  have f := (key_path u base back).2.2
  exact (h.saved sep).trans (f.scan_frame P)

end Discv5.Step.RISCV64
