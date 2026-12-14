import ImportedProofs.Discv5ENRDecode.ARM64Fetch
import Proofs.Discv5BucketARM64Prologue

namespace Discv5.ENRDecode.ARM64
open Arm64 Image
open Discv5.Bucket.ARM64 (saveOrder loadPair)

set_option maxRecDepth 8192

private def restorePair (s : State) (k : Nat) : State :=
  (loadPair s (s.sp + BitVec.ofNat 64 (16 * k)) (saveOrder k).1 (saveOrder k).2).advancePC

private theorem restorePair_sp (s : State) (k : Nat) (positive : 0 < k) (bound : k < 6) :
    (restorePair s k).sp = s.sp ∧ (restorePair s k).pc = s.pc + 4 ∧
      (restorePair s k).status = s.status ∧ (restorePair s k).mem = s.mem := by
  have casesK : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases casesK with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem restorePair_step {base : BitVec 64} {target : Callee → BitVec 64} {s : State} {k : Nat}
    (pc : s.pc = base + BitVec.ofNat 64 (4 * (298 - k))) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem) (aligned : s.spAligned = true)
    (readA : s.mem.canRead (s.sp + BitVec.ofNat 64 (16 * k)) 8 = true)
    (readB : s.mem.canRead (s.sp + BitVec.ofNat 64 (16 * k) + 8) 8 = true)
    (positive : 0 < k) (bound : k < 6) :
    Step (program base target) s (restorePair s k) := by
  let op := Instr.ldp .W64 false (saveOrder k).1 (saveOrder k).2 (.Offset .sp (BitVec.ofNat 64 (16 * k)))
  have casesK : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  have slot : instruction base target (298 - k) = some op := by
    rcases casesK with rfl | rfl | rfl | rfl | rfl <;> rw [fixedInstruction (by decide)] <;> decide +kernel
  have next : (program base target).evalInst op s = restorePair s k := by
    have eq := Discv5.Bucket.ARM64.load_offset base s (BitVec.ofNat 64 (16 * k))
      (saveOrder k).1 (saveOrder k).2 aligned readA readB
    change execInstWithSvc noSyscalls op s = restorePair s k at eq ⊢
    exact eq
  rw [← next]
  exact stepLoaded (by omega) slot pc loaded live

private def restoreBank (s : State) : Nat → State
  | 0 => s
  | n + 1 => restorePair (restoreBank s n) (5 - n)

private theorem restoreBank_steps {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x494) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem) (aligned : s.spAligned = true)
    (read : ∀ i, i + 8 ≤ 96 → s.mem.canRead (s.sp + BitVec.ofNat 64 i) 8 = true)
    (n : Nat) (bound : n ≤ 5) :
    Steps (program base target) s (restoreBank s n) ∧ (restoreBank s n).sp = s.sp ∧
      (restoreBank s n).pc = base + BitVec.ofNat 64 (4 * (293 + n)) ∧
      (restoreBank s n).status = .Running ∧ (restoreBank s n).mem = s.mem := by
  induction n with
  | zero => exact ⟨.refl _, rfl, pc, live, rfl⟩
  | succ n ih =>
    obtain ⟨path, sp, current, running, memory⟩ := ih (by omega)
    let k := 5 - n
    have positive : 0 < k := by dsimp [k]; omega
    have fit : k < 6 := by dsimp [k]; omega
    have here : (restoreBank s n).pc = base + BitVec.ofNat 64 (4 * (298 - k)) := by
      rw [current, show 298 - k = 293 + n by dsimp [k]; omega]
    have first : (restoreBank s n).mem.canRead ((restoreBank s n).sp + BitVec.ofNat 64 (16 * k)) 8 = true := by
      rw [memory, sp]
      exact read _ (by omega)
    have second : (restoreBank s n).mem.canRead ((restoreBank s n).sp + BitVec.ofNat 64 (16 * k) + 8) 8 = true := by
      rw [memory, sp, BitVec.add_assoc]
      change s.mem.canRead (s.sp + (BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 8)) 8 = true
      rw [← BitVec.ofNat_add]
      exact read _ (by omega)
    have step := restorePair_step here running (memory.symm ▸ loaded)
      (show (restoreBank s n).spAligned = true by simpa only [State.spAligned, sp] using aligned)
      first second positive fit
    obtain ⟨popSP, popPC, popRun, popMem⟩ := restorePair_sp (restoreBank s n) k positive fit
    refine ⟨?_, popSP.trans sp, ?_, popRun.trans running, popMem.trans memory⟩
    · change Steps _ _ (restorePair (restoreBank s n) k)
      exact appendSteps path (.step step (.refl _))
    · change (restorePair (restoreBank s n) k).pc = _
      rw [popPC, current, BitVec.add_assoc]
      change base + (BitVec.ofNat 64 (4 * (293 + n)) + BitVec.ofNat 64 4) = _
      rw [← BitVec.ofNat_add, show 4 * (293 + n) + 4 = 4 * (293 + (n + 1)) by omega]

/-- The ENR epilogue restores the saved registers and exits through the
link value previously stored in the frame. The return sequence writes no memory. -/
theorem restoreFrame {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x494) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem) (aligned : s.spAligned = true)
    (read : ∀ i, i + 8 ≤ 96 → s.mem.canRead (s.sp + BitVec.ofNat 64 i) 8 = true) :
    ∃ out, Steps (program base target) s out ∧ out.mem = s.mem ∧ out.sp = s.sp + 112 ∧
      out.status = .Running ∧ out.pc = s.mem.read64 (s.sp + 8) ∧
      out.readReg64 .x0 = s.readReg64 .x0 ∧
      ∀ i < 6,
        out.readReg64 (saveOrder i).1 = s.mem.read64 (s.sp + BitVec.ofNat 64 (16 * i)) ∧
        out.readReg64 (saveOrder i).2 = s.mem.read64 (s.sp + BitVec.ofNat 64 (16 * i) + 8) := by
  let bank := restoreBank s 5
  let opened := (loadPair (bank.writeReg64 .sp (bank.sp + 112)) bank.sp .x29 .lr).advancePC
  let t := opened.setPC (opened.readReg64 .lr)
  obtain ⟨path, sp, beforePop, running, memory⟩ := restoreBank_steps pc live loaded aligned read 5 (by decide)
  have slotPop : instruction base target 298 =
      some (.ldp .W64 false .x29 .lr (.PostIndex .sp 112)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have slotRet : instruction base target 299 = some (.ret .lr) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have pop : Step (program base target) bank opened := by
    have p := stepLoaded (by decide) slotPop beforePop (memory.symm ▸ loaded) running
    have loadedA : bank.mem.canRead bank.sp 8 = true := by
      change bank.mem.canRead bank.sp 8 = true
      rw [show bank.mem = _ from memory, show bank.sp = _ from sp]
      simpa using read 0 (by decide)
    have loadedB : bank.mem.canRead (bank.sp + 8) 8 = true := by
      rw [show bank.mem = _ from memory, show bank.sp = _ from sp]
      exact read 8 (by decide)
    have bankAligned : bank.spAligned = true := by simpa only [State.spAligned, sp] using aligned
    have calcPop :
        (program base target).evalInst (.ldp .W64 false .x29 .lr (.PostIndex .sp 112)) bank = opened := by
      change (if !bank.spAligned then _ else _) = _
      rw [bankAligned]
      change (if !(bank.mem.canRead bank.sp 8 && bank.mem.canRead (bank.sp + 8) 8) then _ else _) = _
      rw [loadedA, loadedB]
      rfl
    rwa [calcPop] at p
  have afterPop : opened.pc = base + BitVec.ofNat 64 (4 * 299) := by
    change bank.pc + 4 = _
    rw [show bank.pc = _ from beforePop, BitVec.add_assoc]
    rfl
  have ret : Step (program base target) opened t :=
    stepLoaded (by decide) slotRet afterPop (show (program base target).CodeLoaded opened.mem from memory.symm ▸ loaded)
      (show opened.status = .Running from running)
  have chain : Steps (program base target) s t := by
    change Steps _ s bank at path
    exact appendSteps path (.step pop (.step ret (.refl _)))
  refine ⟨t, chain, memory, ?_, running, ?_, rfl, ?_⟩
  · change bank.sp + 112 = _
    rw [show bank.sp = _ from sp]
  · change bank.mem.read64 (bank.sp + 8) = _
    rw [show bank.mem = _ from memory, show bank.sp = _ from sp]
  · intro i inside
    have casesI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases casesI with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [Nat.mul_zero, BitVec.add_zero]
      exact ⟨rfl, rfl⟩
    all_goals exact ⟨rfl, rfl⟩

end Discv5.ENRDecode.ARM64
