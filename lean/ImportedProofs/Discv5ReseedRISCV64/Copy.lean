import ImportedProofs.Discv5ReseedRISCV64.CallSites
import Equal.Discv5CopyRISCV64

namespace Discv5.Reseed.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Copy.RISCV64 in
abbrev CopyLayout := Discv5.Copy.RISCV64.Placement

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

/-- Exact handoff through the independently registered native Copy theorem.
The physical output frame belongs to the Reseed private stack. -/
theorem copyReturns {view : TranslatedMemory} {p : CopyLayout} {m : RegisterMachine}
    {base : Addr} (entry : Discv5.Copy.RISCV64.Entry p base m)
    (privateOutput : ∀ a, Discv5.Copy.RISCV64.outputBacking p m a.toNat → view.owned a) :
    ∃ out events, Discv5.Copy.RISCV64.Call base m out events ∧
      events.length = 7 * (Discv5.Copy.RISCV64.output m).size + 2 ∧
      Discv5.Copy.RISCV64.Kept m out ∧
      out.regs.get? .x2 = m.regs.get? .x2 ∧
      out.regs.get? .PC = some (Discv5.Copy.RISCV64.link m) ∧
      (Discv5.Copy.RISCV64.inputBytes p out (Discv5.Copy.RISCV64.output m).size
        (Discv5.Copy.RISCV64.pointer m) = Discv5.Copy.RISCV64.disclosed p m) ∧
      RAMFrame view.owned m out := by
  obtain ⟨⟨out, events, call, length⟩, _⟩ := _root_.RISCV64.discv5_copy.equal.termination p base m entry
  obtain ⟨kept, stack, pc⟩ := _root_.RISCV64.discv5_copy.equal.abi p base m out events entry call
  obtain ⟨bytes, _⟩ := _root_.RISCV64.discv5_copy.equal.reference p base m out events entry call
  obtain ⟨_, _, _, frame, ram⟩ := _root_.RISCV64.discv5_copy.equal.memorySafety p base m out events entry call
  exact ⟨out, events, call, length, kept, stack, pc, bytes, ⟨fun a apart =>
    frame a.toNat (fun writes => apart (privateOutput a writes)),ram.present⟩⟩

end Discv5.Reseed.RISCV64
