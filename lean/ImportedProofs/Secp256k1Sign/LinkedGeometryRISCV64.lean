import ImportedProofs.Secp256k1Sign.CopyProjectionRISCV64
import ImportedProofs.Secp256k1Sign.HashCallRISCV64

namespace Discv5.IDSign.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Copy.RISCV64 (codeRegion Placement Entry CodeLoaded LinuxBoundary input output)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)

theorem CopyEdge.native_geometry (copy : CopyEdge) (linked : LinkLayout) :
    let base := linkedAddress linked
    let target := copy.address linked base
    (codeRegion target).Valid ∧ target.toNat % 4 = 0 ∧
      Sail.BitVec.access (base + copy.resume) 0 = 0#1 ∧
      ¬(codeRegion target).Contains (base + copy.resume) := by
  cases copy <;> cases linked <;> simp only [Discv5.Baseline.Region.Valid, Discv5.Baseline.Region.Contains] <;> decide +kernel

theorem linked_call_alignment (edge : Edge) (linked : LinkLayout) :
    Sail.BitVec.access (linkedAddress linked + edge.targetOffset linked) 0 = 0#1 := by
  cases edge <;> cases linked <;> decide +kernel

theorem linked_call_even (edge : Edge) (linked : LinkLayout) :
    (linkedAddress linked + BitVec.ofNat 64 (edge.site linked).offset).toNat % 2 = 0 := by
  cases edge <;> cases linked <;> decide +kernel

theorem CopyEdge.native_entry (copy : CopyEdge) (linked : LinkLayout)
    {layout : TranslatedMemory} {p : Placement} {m : RegisterMachine} {s : CPU}
    (view : VirtualState layout m (copy.edge.entryState linked (linkedAddress linked) s))
    (pc : s.pc = linkedAddress linked + BitVec.ofNat 64 (copy.edge.site linked).offset)
    (loaded : CodeLoaded p (copy.address linked (linkedAddress linked)) m)
    (inputFit : (input m).Valid) (outputFit : (output m).Valid)
    (buffers : (input m).Disjoint (output m))
    (codeOutput : (codeRegion (copy.address linked (linkedAddress linked))).Disjoint (output m))
    (stack : (s.reg 2).toNat % 16 = 0)
    (returnExecutable : p.executable (linkedAddress linked + copy.resume))
    (ram : LinuxBoundary p m (codeRegion (copy.address linked (linkedAddress linked))) (input m) (output m)) :
    Entry p (copy.address linked (linkedAddress linked)) m := by
  have gpr10 := view.regs.gprs 10
  have gpr11 := view.regs.gprs 11
  have gpr12 := view.regs.gprs 12
  have gpr1 := view.regs.gprs 1
  have gpr2 := view.regs.gprs 2
  rw [show readGpr m 10 = (m.regs.get? .x10).map id from rfl, Option.map_id, id_eq] at gpr10
  rw [show readGpr m 11 = (m.regs.get? .x11).map id from rfl, Option.map_id, id_eq] at gpr11
  rw [show readGpr m 12 = (m.regs.get? .x12).map id from rfl, Option.map_id, id_eq] at gpr12
  rw [show readGpr m 1 = (m.regs.get? .x1).map id from rfl, Option.map_id, id_eq] at gpr1
  rw [show readGpr m 2 = (m.regs.get? .x2).map id from rfl, Option.map_id, id_eq] at gpr2
  rw [copy.resume_value linked (linkedAddress linked) s pc] at gpr1
  have stackValue : (copy.edge.entryState linked (linkedAddress linked) s).reg 2 = s.reg 2 := by
    simp (config := {decide := true}) [CPU.reg, CPU.put, Edge.entryState]
  rw [stackValue] at gpr2
  have link : Discv5.Copy.RISCV64.link m = linkedAddress linked + copy.resume := by
    simp [Discv5.Copy.RISCV64.link, gpr1]
  obtain ⟨fit, aligned, returnAligned, outside⟩ := copy.native_geometry linked
  refine ⟨loaded, view.regs.pc, ?_, ?_, ?_, ?_, fit, inputFit, buffers, outputFit, codeOutput,
    aligned, ⟨s.reg 2, gpr2, stack⟩, ?_, ?_, ?_, ram⟩
  · simp [Discv5.Copy.RISCV64.pointer, gpr10]
  · simp [Discv5.Copy.RISCV64.sourcePointer, gpr11]
  · simp [Discv5.Copy.RISCV64.count, gpr12]
  · rw [link]
    exact gpr1
  · rwa [link]
  · rwa [link]
  · rwa [link]

end Discv5.IDSign.RISCV64
