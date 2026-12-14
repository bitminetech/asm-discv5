import ImportedProofs.Discv5SendWhoareyouRISCV64.Layout
import ImportedProofs.Discv5SendWhoareyouRISCV64.Begin

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.Baseline (Region)
open Discv5.Copy.RISCV64 (codeRegion LinuxBoundary CodeLoaded)

set_option maxRecDepth 20000
set_option maxHeartbeats 4800000

private theorem segment_bytes (segment : CopySegment) :
    (BitVec.ofNat 64 segment.bytes).toNat = segment.bytes := by cases segment <;> decide

private theorem segment_sizes (original : CPU) (segment : CopySegment) :
    (segment.source original).size = segment.bytes ∧ (segment.target original).size = segment.bytes := by
  cases segment <;> exact ⟨rfl, rfl⟩

structure CopyRegisters (original current : CPU) (segment : CopySegment) : Prop where
  out : current.reg 10#5 = (segment.target original).base
  src : current.reg 11#5 = (segment.source original).base
  count : current.reg 12#5 = BitVec.ofNat 64 segment.bytes

theorem header_copy_registers (original : CPU) :
    CopyRegisters original (Fragment.header.run original) .header := by
  have ⟨_, _, _, _, _, _, dst, src, len⟩ := header_arguments original
  refine ⟨?_, src, len⟩
  change (Fragment.header.run original).reg 10#5 = original.reg 10#5 + 11040#64
  rw [dst, BitVec.add_assoc]
  rfl

theorem copy_regions {binary : Binary} {base : Addr} {s original : CPU}
    {layout : TranslatedMemory} {before child : RegisterMachine} {segment : CopySegment}
    (call : LinkedCall binary base segment.callee s layout before child)
    (args : CopyRegisters original s segment) :
    Discv5.Copy.RISCV64.input child = segment.source original ∧
      Discv5.Copy.RISCV64.output child = segment.target original := by
  have stable (reg : Reg) (other : reg ≠ 1#5) :
      (segment.callee.enter binary base s).reg reg = s.reg reg := by
    change (s.put 1#5 (segment.callee.resume base)).reg reg = _
    rw [reg_put]
    by_cases x0 : reg = 0
    · subst reg
      exact (if_pos rfl).trans (reg_zero s).symm
    · rw [if_neg x0, if_neg other]
  have a0 := call.afterView.regs.gprs 10#5
  have a1 := call.afterView.regs.gprs 11#5
  have a2 := call.afterView.regs.gprs 12#5
  rw [show readGpr child 10#5 = (child.regs.get? .x10).map id from rfl,
    Option.map_id, stable _ (by decide), args.out] at a0
  rw [show readGpr child 11#5 = (child.regs.get? .x11).map id from rfl,
    Option.map_id, stable _ (by decide), args.src] at a1
  rw [show readGpr child 12#5 = (child.regs.get? .x12).map id from rfl,
    Option.map_id, stable _ (by decide), args.count] at a2
  constructor
  · unfold Discv5.Copy.RISCV64.input Discv5.Copy.RISCV64.sourcePointer Discv5.Copy.RISCV64.count
    rw [show child.regs.get? .x11 = _ from a1, show child.regs.get? .x12 = _ from a2]
    simp only [Option.getD_some, segment_bytes]
    cases segment <;> rfl
  · unfold Discv5.Copy.RISCV64.output Discv5.Copy.RISCV64.pointer Discv5.Copy.RISCV64.count
    rw [show child.regs.get? .x10 = _ from a0, show child.regs.get? .x12 = _ from a2]
    simp only [Option.getD_some, segment_bytes]
    cases segment <;> rfl


theorem copy_entry {binary : Binary} {base : Addr} {s original : CPU}
    {layout : TranslatedMemory} {before child : RegisterMachine}
    {segment : CopySegment} {p : Discv5.Copy.RISCV64.Placement}
    (call : LinkedCall binary base segment.callee s layout before child)
    (args : CopyRegisters original s segment)
    (loaded : CodeLoaded p (segment.callee.target binary base) child)
    (textFit : (codeRegion (segment.callee.target binary base)).Valid)
    (textAligned : (segment.callee.target binary base).toNat % 4 = 0)
    (stackAligned : (s.reg 2#5).toNat % 16 = 0)
    (returnEven : (segment.callee.resume base).toNat % 2 = 0)
    (returnExec : p.executable (segment.callee.resume base))
    (returnOutside : ¬(codeRegion (segment.callee.target binary base)).Contains (segment.callee.resume base))
    (validScratch : (scratch original).Valid)
    (validChallenge : (challengeSlot original).Valid)
    (apart : (challengeSlot original).Disjoint (scratch original))
    (codeApart : (codeRegion (segment.callee.target binary base)).Disjoint (segment.target original))
    (ram : LinuxBoundary p child (codeRegion (segment.callee.target binary base))
      (segment.source original) (segment.target original)) :
    Discv5.Copy.RISCV64.Entry p (segment.callee.target binary base) child := by
  have registers := call.afterView.regs
  have sameRegs (r : Reg) (notLink : r ≠ 1#5) :
      (segment.callee.enter binary base s).reg r = s.reg r := by
    change (s.put 1#5 (segment.callee.resume base)).reg r = _
    rw [reg_put]
    by_cases x0 : r = 0
    · subst r
      exact (if_pos rfl).trans (reg_zero s).symm
    · rw [if_neg x0, if_neg notLink]
  have a0 := registers.gprs 10#5
  have a1 := registers.gprs 11#5
  have a2 := registers.gprs 12#5
  have sp := registers.gprs 2#5
  have lr := registers.gprs 1#5
  rw [show readGpr child 10#5 = (child.regs.get? .x10).map id from rfl,
    Option.map_id, sameRegs _ (by decide), args.out] at a0
  rw [show readGpr child 11#5 = (child.regs.get? .x11).map id from rfl,
    Option.map_id, sameRegs _ (by decide), args.src] at a1
  rw [show readGpr child 12#5 = (child.regs.get? .x12).map id from rfl,
    Option.map_id, sameRegs _ (by decide), args.count] at a2
  rw [show readGpr child 2#5 = (child.regs.get? .x2).map id from rfl,
    Option.map_id, sameRegs _ (by decide)] at sp
  have savedLink : (segment.callee.enter binary base s).reg 1#5 = segment.callee.resume base := by
    change (s.put 1#5 (segment.callee.resume base)).reg 1#5 = _
    simp [reg_put]
  rw [show readGpr child 1#5 = (child.regs.get? .x1).map id from rfl, Option.map_id, savedLink] at lr
  obtain ⟨src, dst⟩ := copy_regions call args
  have ret : Discv5.Copy.RISCV64.link child = segment.callee.resume base := by
    simp only [Discv5.Copy.RISCV64.link, show child.regs.get? .x1 = _ from lr, Option.getD_some]
  obtain ⟨sourceFit, targetFit, separated, _, _⟩ := segment.geometry validScratch validChallenge apart
  refine ⟨loaded, registers.pc, ?_, ?_, ?_, ?_, textFit, src ▸ sourceFit, ?_, dst ▸ targetFit,
    ?_, textAligned, ⟨s.reg 2#5, sp, stackAligned⟩, ?_, ?_, ?_, ?_⟩
  · simp only [Discv5.Copy.RISCV64.pointer, show child.regs.get? .x10 = _ from a0, Option.getD_some]
  · simp only [Discv5.Copy.RISCV64.sourcePointer, show child.regs.get? .x11 = _ from a1, Option.getD_some]
  · simp only [Discv5.Copy.RISCV64.count, show child.regs.get? .x12 = _ from a2, Option.getD_some]
  · simp only [Discv5.Copy.RISCV64.link, show child.regs.get? .x1 = _ from lr, Option.getD_some]
  · rw [src, dst]; exact separated
  · rw [dst]; exact codeApart
  · rw [ret]
    exact Discv5.RISCV64.LinuxRAM.halfword_aligned_of_toNat _ returnEven
  · rw [ret]; exact returnExec
  · rw [ret]; exact returnOutside
  · rw [src, dst]; exact ram


end Discv5.SendWhoareyou.RISCV64
