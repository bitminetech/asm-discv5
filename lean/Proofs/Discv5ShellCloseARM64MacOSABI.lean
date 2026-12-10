import Proofs.Discv5ShellCloseARM64MacOSExecution

namespace Discv5.ShellClose.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ShellClose.Linux (Socket DescriptorTable closed)
open Discv5.ShellClose.MacOS (Completion)
open Discv5.ShellNow.ARM64.System (ABI popFinal popPair saved sitePC)
open Discv5.Bucket.ARM64 (saveOrder)

set_option maxRecDepth 7500
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

private theorem regOther (u : State) (w r : BitVec 5) (v : Address) (other : r ≠ w) :
    (u.writeReg64 (.gpr w) v).regs.read r = u.regs.read r := by
  by_cases ignored : (w == 31#5) = true
  · simp only [State.writeReg64, ignored, if_true]
  · simp only [State.writeReg64, ignored, Bool.false_eq_true, if_false, RegFile.read, RegFile.write, other]

@[simp] private theorem regPC (u : State) (pc : Address) (r : BitVec 5) :
    (u.setPC pc).regs.read r = u.regs.read r := rfl

@[simp] private theorem regSP (u : State) (p : Address) (r : BitVec 5) :
    (u.writeReg64 .sp p).regs.read r = u.regs.read r := rfl

@[simp] private theorem regMem (u : State) (m : Memory) (r : BitVec 5) :
    (u.setMem m).regs.read r = u.regs.read r := rfl

@[simp] private theorem regFlags (u : State) (p : PState) (r : BitVec 5) :
    (u.setPState p).regs.read r = u.regs.read r := rfl

@[simp] private theorem regAdvance (u : State) (r : BitVec 5) :
    u.advancePC.regs.read r = u.regs.read r := rfl

private theorem restoreGeneral (s u : State) (r : BitVec 5)
    (same : r ≠ 19#5 → r ≠ 29#5 → r ≠ 30#5 → u.regs.read r = s.regs.read r) :
    (exit s u).regs.read r = s.regs.read r := by
  by_cases h19 : r = 19#5
  · subst r; rfl
  by_cases h20 : r = 20#5
  · subst r; rfl
  by_cases h21 : r = 21#5
  · subst r; rfl
  by_cases h22 : r = 22#5
  · subst r; rfl
  by_cases h23 : r = 23#5
  · subst r; rfl
  by_cases h24 : r = 24#5
  · subst r; rfl
  by_cases h29 : r = 29#5
  · subst r; rfl
  by_cases h30 : r = 30#5
  · subst r; rfl
  simp only [exit, popThree, popPair, popFinal, saveOrder, Reg.lr]
  repeat' first
    | rw [regPC]
    | rw [regSP]
    | rw [regAdvance]
    | rw [regOther _ 19 r _ h19]
    | rw [regOther _ 20 r _ h20]
    | rw [regOther _ 21 r _ h21]
    | rw [regOther _ 22 r _ h22]
    | rw [regOther _ 23 r _ h23]
    | rw [regOther _ 24 r _ h24]
    | rw [regOther _ 29 r _ h29]
    | rw [regOther _ (30#5) r _ h30]
  exact same h19 h29 h30

private theorem select_keeps (s : State) (r : BitVec 5) (h0 : r ≠ 0#5) (h19 : r ≠ 19#5) (h29 : r ≠ 29#5) :
    (selected s).regs.read r = s.regs.read r := by
  simp only [selected, markedFlags, loaded, held, saved, Reg.x0]
  repeat' first
    | rw [regPC]
    | rw [regSP]
    | rw [regMem]
    | rw [regFlags]
    | rw [regOther _ (0#5) r _ h0]
    | rw [regOther _ 19 r _ h19]
    | rw [regOther _ 29 r _ h29]


private theorem helperIndexReg (u : State) (v : Address) (r : BitVec 5) (h : r ≠ 16#5) :
    (u.writeReg .W32 (.gpr 16) v).regs.read r = u.regs.read r := by
  change (u.writeReg64 (.gpr 16) ((v.truncate 32).zeroExtend 64)).regs.read r = _
  exact regOther _ _ _ _ h

private theorem bindReg (loader : Loader) (regs : Registers) (s : State) (r : BitVec 5) (keep : 18 ≤ r.toNat) :
    (bindReturn s.pc loader.closeAPI regs (atBinder loader s)).regs.read r =
      (atBinder loader s).regs.read r := by
  change (if r ≠ 0 ∧ r.toNat < 18 then regs.binderScratch r else (atBinder loader s).regs.read r) = _
  rw [if_neg (fun conflict => by omega)]

private theorem native_keeps (loader : Loader) (regs : Registers) (c : Completion) (s : State)
    (r : BitVec 5) (keep : 18 ≤ r.toNat) (h19 : r ≠ 19#5) (h29 : r ≠ 29#5) (h30 : r ≠ 30#5) :
    (nativeState loader regs c s).regs.read r = s.regs.read r := by
  have h0 : r ≠ 0#5 := by intro h; subst r; contradiction
  have h16 : r ≠ 16#5 := by intro h; subst r; contradiction
  have h17 : r ≠ 17#5 := by intro h; subst r; contradiction
  have noScratch : ¬ (r.toNat < 18 ∨ r = 30#5) := not_or.mpr ⟨by omega, h30⟩
  change (if r = 0#5 then c.result.zeroExtend 64 else
    if r.toNat < 18 ∨ r = 30#5 then regs.scratch r else (atClose loader regs s).regs.read r) = _
  rw [if_neg h0, if_neg noScratch]
  cases mode : loader.binding
  · rw [atClose, mode]
    change (bindReturn s.pc loader.closeAPI regs (atBinder loader s)).regs.read r = _
    rw [bindReg _ _ _ _ keep]
    simp only [atBinder, binderPointer, binderPage, helperSaved,
      cookieReady, cookiePage, sharedHelper, helperIndex, helperEntry, Discv5.Bucket.ARM64.savePair,
      regPC, regSP, regMem, helperIndexReg _ _ _ h16, regOther _ 16 r _ h16, regOther _ 17 r _ h17]
    simp only [afterStub, afterStubFrom, stubPointer, stubPointerFrom, stubPage, stubPageFrom, atStub, Reg.lr, regPC, regOther _ 16 r _ h16, regOther _ (30#5) r _ h30]
    exact select_keeps s r h0 h19 h29
  · simp only [atClose, mode, afterStub, afterStubFrom, stubPointer, stubPointerFrom, stubPage, stubPageFrom, atStub, Reg.lr, regPC,
      regOther _ 16 r _ h16, regOther _ (30#5) r _ h30]
    exact select_keeps s r h0 h19 h29

private theorem closeVector (regs : Registers) (c : Completion) (u : State) (r : BitVec 5)
    (preserve : 8 ≤ r.toNat ∧ r.toNat < 16) :
    ((closeReturn regs c u).vregs.read r).truncate 64 = (u.vregs.read r).truncate 64 := by
  change BitVec.truncate 64 (if 8 ≤ r.toNat ∧ r.toNat < 16 then (_ : BitVec 128) else _) = _
  rw [if_pos preserve]
  exact BitVec.setWidth_append_eq_right

private theorem bindVector (s : State) (loader : Loader) (regs : Registers) (r : BitVec 5)
    (preserve : 8 ≤ r.toNat ∧ r.toNat < 16) :
    ((bindReturn s.pc loader.closeAPI regs (atBinder loader s)).vregs.read r).truncate 64 =
      ((atBinder loader s).vregs.read r).truncate 64 := by
  change BitVec.truncate 64 (if 8 ≤ r.toNat ∧ r.toNat < 16 then (_ : BitVec 128) else _) = _
  rw [if_pos preserve]
  exact BitVec.setWidth_append_eq_right

theorem terminalABI {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : State} (entry : Entry loader owned table s) (regs : Registers) (c : Completion) :
    ABI s (terminal loader regs c s) := by
  refine ⟨rfl, ?_, rfl, ?_, ?_⟩
  · have unchanged (u : State) : (exit s (clearStatus s u)).status = u.status := rfl
    rw [terminal, unchanged]
    exact (readyRestoring entry regs c).running
  · intro r keep
    apply restoreGeneral
    intro h19 h29 h30
    have h0 : r ≠ 0#5 := by intro h; subst r; contradiction
    have h9 : r ≠ 9#5 := by intro h; subst r; contradiction
    rw [clearStatus, regPC, regOther _ (0#5) r _ h0]
    unfold ready
    split
    · exact select_keeps s r h0 h19 h29
    · rw [writeSentinel, regPC, regMem, markSentinel, regPC, regOther _ 9 r _ h9]
      exact native_keeps loader regs c s r keep h19 h29 h30
  · intro r low high
    have unchanged (u : State) : (exit s (clearStatus s u)).vregs.read r = u.vregs.read r := rfl
    rw [terminal, unchanged]
    unfold ready
    split
    · rfl
    · have unchangedNative (u : State) : (writeSentinel s (markSentinel s u)).vregs.read r = u.vregs.read r := rfl
      rw [unchangedNative, nativeState, closeVector _ _ _ _ ⟨low,high⟩]
      cases mode : loader.binding
      · simp only [atClose, mode, bindVector _ _ _ _ ⟨low,high⟩]; rfl
      · simp only [atClose, mode]; rfl

end Discv5.ShellClose.ARM64.MacOS
