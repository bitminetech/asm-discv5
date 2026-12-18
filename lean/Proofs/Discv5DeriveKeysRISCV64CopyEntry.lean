import Proofs.Discv5DeriveKeysRISCV64CopyImage

namespace Discv5.DeriveKeys.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.Copy.RISCV64 (Entry Placement CodeLoaded LinuxBoundary codeRegion input output
  pointer sourcePointer count link virtualMemory)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)

set_option maxRecDepth 12000

variable {s u : CPU} {piece : Piece} {layout : TranslatedMemory}
  {p : Placement} {m : RegisterMachine}

def nativeSource (piece : Piece) (s : CPU) : Discv5.Baseline.Region :=
  ⟨piece.input (buffers s) (protocol s), piece.size⟩

def nativeDest (piece : Piece) (s : CPU) : Discv5.Baseline.Region :=
  ⟨workspace s + BitVec.ofNat 64 piece.offset, piece.size⟩

theorem CopySite.code (e : CopySite piece s u) (image : CopyImage s)
    (view : VirtualState layout m u) (mapping : ∀ a, p.physical a = layout.backing a)
    (observed : ∀ a, (copyRegion s).Contains a → layout.observed a) :
    CodeLoaded p (copyBase s) m := by
  intro i
  let a := copyBase s + BitVec.ofNat 64 i.val
  have seen := observed _ (caller_region_contains_offset _ image.valid i.val i.isLt)
  change virtualMemory p m a = _
  unfold virtualMemory
  rw [mapping]
  change (m.mem[(layout.backing a).toNat]?).getD 0 = _
  rw [view.ram a seen]
  exact e.loaded image i

theorem CopySite.registers (e : CopySite piece s u) (view : VirtualState layout m u) :
    pointer m = workspace s + BitVec.ofNat 64 piece.offset ∧
    sourcePointer m = piece.input (buffers s) (protocol s) ∧
    (Discv5.Copy.RISCV64.count m).toNat = piece.size ∧ Discv5.Copy.RISCV64.link m = resumePC piece s := by
  have a := view.regs.gprs 10
  have b := view.regs.gprs 11
  have c := view.regs.gprs 12
  have d := view.regs.gprs 1
  rw [show readGpr m 10 = (m.regs.get? .x10).map id from rfl, Option.map_id, id_eq] at a
  rw [show readGpr m 11 = (m.regs.get? .x11).map id from rfl, Option.map_id, id_eq] at b
  rw [show readGpr m 12 = (m.regs.get? .x12).map id from rfl, Option.map_id, id_eq] at c
  rw [show readGpr m 1 = (m.regs.get? .x1).map id from rfl, Option.map_id, id_eq] at d
  simp only [pointer, sourcePointer, Discv5.Copy.RISCV64.count, Discv5.Copy.RISCV64.link, a, b, c, d, Option.getD_some]
  exact ⟨e.dst, e.src, e.count, e.link⟩

theorem CopySite.entry (e : CopySite piece s u) (h : Layout s) (image : CopyImage s)
    (view : VirtualState layout m u) (mapping : ∀ a, p.physical a = layout.backing a)
    (observed : ∀ a, (copyRegion s).Contains a → layout.observed a)
    (executable : p.executable (resumePC piece s))
    (ram : LinuxBoundary p m (codeRegion (copyBase s)) (nativeSource piece s) (nativeDest piece s)) :
    Entry p (copyBase s) m := by
  obtain ⟨dst, src, len, lr⟩ := e.registers view
  have inputRegion : input m = nativeSource piece s := by rw [input, src, len]; rfl
  have outputRegion : output m = nativeDest piece s := by rw [output, dst, len]; rfl
  have pc := view.regs.pc
  rw [e.pc] at pc
  have gpr10 := view.regs.gprs 10
  rw [show readGpr m 10 = (m.regs.get? .x10).map id from rfl, Option.map_id, id_eq] at gpr10
  have gpr11 := view.regs.gprs 11
  rw [show readGpr m 11 = (m.regs.get? .x11).map id from rfl, Option.map_id, id_eq] at gpr11
  have gpr12 := view.regs.gprs 12
  rw [show readGpr m 12 = (m.regs.get? .x12).map id from rfl, Option.map_id, id_eq] at gpr12
  have gpr1 := view.regs.gprs 1
  rw [show readGpr m 1 = (m.regs.get? .x1).map id from rfl, Option.map_id, id_eq] at gpr1
  have gpr2 := view.regs.gprs 2
  rw [show readGpr m 2 = (m.regs.get? .x2).map id from rfl, Option.map_id, id_eq] at gpr2
  rw [e.stack] at gpr2
  refine ⟨e.code image view mapping observed, pc, ?_, ?_, ?_, ?_, image.valid,
    ?_, ?_, ?_, ?_, image.aligned, ⟨frameSP s, gpr2, h.copyAlignment⟩, ?_, ?_, ?_, ?_⟩
  · simp [pointer, gpr10]
  · simp [sourcePointer, gpr11]
  · simp [Discv5.Copy.RISCV64.count, gpr12]
  · simp [Discv5.Copy.RISCV64.link, gpr1]
  · rw [inputRegion]; exact piece.valid h.buffersValid image.label.valid
  · rw [inputRegion, outputRegion]
    exact fun a left right => piece.separate h.buffersValid image.label.separate a
      ⟨h.copyInside piece a right, left⟩
  · rw [outputRegion]; exact h.target piece
  · rw [outputRegion]
    exact fun a left right => image.separate a ⟨h.copyInside piece a right, left⟩
  · rw [lr]; exact image.even piece
  · rw [lr]; exact executable
  · rw [lr]; exact return_outside s piece
  · rw [inputRegion, outputRegion]; exact ram

end Discv5.DeriveKeys.RISCV64
