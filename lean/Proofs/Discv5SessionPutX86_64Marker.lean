import Proofs.Discv5SessionPutX86_64Image
import Reference.Discv5SessionPut
import Std.Tactic.BVDecide
import X86.Theorems
import Proofs.Discv5BucketX86_64Execute

namespace Discv5.SessionPut.X86_64
open X86

theorem add_carry_max (now : Val) :
    Flags.addCF .q now 1 = (now == 0xffffffffffffffff#64) := by
  by_cases h : now = 0xffffffffffffffff#64
  · subst now; decide
  · have bound := now.isLt
    have ne : now.toNat ≠ 18446744073709551615 := by
      intro e
      apply h
      apply BitVec.eq_of_toNat_eq
      simpa using e
    have less : now.toNat < 18446744073709551615 := by omega
    simp [Flags.addCF, Value.uval, Value.trunc_q, Size.bits, h, Nat.not_le.mpr less]

theorem add_sbb_marker (now : Val) :
    Flags.sbbResult .q (Flags.addResult .q now 1) 0 (Flags.addCF .q now 1) =
      Discv5.SessionPut.saturatedMarker now := by
  rw [add_carry_max]
  simp only [Flags.sbbResult, Flags.addResult, Value.trunc_q, Flags.carryVal,
    Discv5.SessionPut.saturatedMarker]
  by_cases h : now = 0xffffffffffffffff#64
  · subst now; decide
  · simp [h]

theorem marker_steps (s : Cpu) (live : s.ms = none) :
    let afterAdd := step ⟨.bin .add .q (.reg .rax) (.imm 1), 4⟩ s
    let afterSbb := step ⟨.bin .sbb .q (.reg .rax) (.imm 0), 4⟩ afterAdd
    afterSbb.regs.rax = Discv5.SessionPut.saturatedMarker s.regs.rax := by
  dsimp only
  rw [Discv5.Bucket.X86_64.immediate_add s .rax 1 4 live]
  rw [X86.step_sbb_reg_op .q .rax false (.imm 0) (by simpa [Cpu.setRip, Cpu.setReg, Cpu.setFlags] using live) (by decide)]
  simpa [Cpu.setRip, Cpu.setReg, Cpu.setFlags, Cpu.getReg, Cpu.readOperand,
    Value.writeView_q, Flags.add, Flags.addResult] using add_sbb_marker s.regs.rax

theorem marker_replay {base stop : Discv5.Baseline.Address} {s : Cpu}
    (loaded : ImageLoaded base s.mem) (live : s.ms = none)
    (here : s.rip = sitePC base (47 : Site))
    (away : s.rip ≠ stop) (awayNext : s.rip + 4#64 ≠ stop) :
    let a : Instr := ⟨.bin .add .q (.reg .rax) (.imm 1), 4⟩
    let b : Instr := ⟨.bin .sbb .q (.reg .rax) (.imm 0), 4⟩
    let mid := step a s
    let final := step b mid
    Replay base stop s [observe s a, observe mid b] final ∧
      final.regs.rax = Discv5.SessionPut.saturatedMarker s.regs.rax := by
  dsimp only
  have opA : instructionAt (47 : Site) = ⟨.bin .add .q (.reg .rax) (.imm 1), 4⟩ := by decide +kernel
  have opB : instructionAt (48 : Site) = ⟨.bin .sbb .q (.reg .rax) (.imm 0), 4⟩ := by decide +kernel
  let mid := step ⟨.bin .add .q (.reg .rax) (.imm 1), 4⟩ s
  have effect : mid = (((s.setFlags (Flags.add .q s.regs.rax 1 s.flags)).setReg .q .rax
      (s.regs.rax + 1)).setRip (s.rip + 4#64)) := by
    exact Discv5.Bucket.X86_64.immediate_add s .rax 1 4 live
  have midLive : mid.ms = none := by simpa [effect, Cpu.setRip, Cpu.setReg, Cpu.setFlags] using live
  have midMem : mid.mem = s.mem := by simp [effect, Cpu.setRip, Cpu.setReg, Cpu.setFlags]
  have midPc : mid.rip = sitePC base (48 : Site) := by
    simp only [effect, Cpu.setRip, Cpu.setReg, Cpu.setFlags]
    rw [here]
    simp only [sitePC, offsets, BitVec.add_assoc]
    rfl
  have midAway : mid.rip ≠ stop := by simpa [effect, Cpu.setRip, Cpu.setReg, Cpu.setFlags] using awayNext
  have fA := fetch_site base s (47 : Site) loaded here
  have fB := fetch_site base mid (48 : Site) (by simpa [midMem] using loaded) midPc
  rw [opA] at fA
  rw [opB] at fB
  constructor
  · exact .next live away fA (.next midLive midAway fB (.done _))
  · exact marker_steps s live

end Discv5.SessionPut.X86_64
