import ImportedProofs.Secp256k1Sign.StepBodyPathX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

def keyTest : List Instr :=
  [⟨.mov .q (.reg .rcx) (.reg .rax),3⟩,⟨.mov .d (.reg .rax) (.imm 3),5⟩,
   ⟨.bin .test .q (.reg .rcx) (.reg .rcx),3⟩,⟨.jcc .ne 282,6⟩]
def keyDone : List Instr := [⟨.jmp (.rel 48),2⟩]

def keySites : List (Nat × Instr) :=
  [411,414,419,422,428].zip (keyTest ++ keyDone)

set_option maxHeartbeats 26000000 in
theorem key_decoded (l : LinkLayout) :
    ∀ p ∈ keySites, decodeAt l p.1 = some p.2 := by
  have all : keySites.all (fun p => decide (decodeAt l p.1 = some p.2)) = true := by
    cases l <;> decide +kernel
  intro p member
  exact of_decide_eq_true (List.all_eq_true.mp all p member)

theorem key_test (s : Cpu) (base : Word) (pc : s.rip = base+411)
    (live : s.ms = none)
    (bad : canonical (base+710) = true) :
    let t := execute keyTest s
    t.rip = base+(if s.regs.rax = 0 then 428 else 710) ∧
    t.regs.rax = 3 ∧ Frame s t := by
  simp only [keyTest,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_reg _ _ _ live,step_mov_reg_imm _ _ _ (by exact live),
    step_test_reg_reg _ _ _ (by exact live)]
  rw [guard_branch _ base 428 282 710 6 .ne (s.regs.rax ≠ 0)
    (by simp [pc,BitVec.add_assoc]) rfl (by exact live) bad (by
      apply Bool.eq_iff_iff.mpr
      simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Cpu.getReg,Regs.get,Regs.set])]
  simp [Cpu.setRip,Regs.set,Cpu.getReg,Regs.get]
  exact ⟨rfl,live,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def keyPath (result : Word) :=
  if result = 0 then keyTest ++ keyDone else keyTest

theorem key_path (s : Cpu) (base : Word) (pc : s.rip = base+411)
    (live : s.ms = none)
    (bad : canonical (base+710) = true)
    (ok : canonical (base+478) = true) :
    let t := execute (keyPath (s.regs.rax)) s
    t.rip = base+(if s.regs.rax == 0 then 478 else 710) ∧
    t.regs.rax = 3 ∧ Frame s t := by
  obtain ⟨p,err,f⟩ := key_test s base pc live bad
  unfold keyPath
  by_cases h : s.regs.rax = 0
  · rw [if_pos h] at p
    rw [if_pos h,execute_append,if_pos (beq_iff_eq.mpr h)]
    let u := execute keyTest s
    have addr : u.rip + BitVec.ofNat 64 2 + 48 = base + 478 := by
      change (execute keyTest s).rip + 2 + 48 = _
      rw [p,BitVec.add_assoc,BitVec.add_assoc]; rfl
    change (let t := step ⟨.jmp (.rel 48),2⟩ u
            t.rip = _ ∧ t.regs.rax = _ ∧ Frame s t)
    rw [step_jmp_rel 48 f.live (addr.symm ▸ ok)]
    exact ⟨addr,err,f.live,f.direction,f.memory,f.stack,f.node,f.tick,f.events,f.scratch,
      f.actions,f.cursor⟩
  · rw [if_neg h] at p
    rw [if_neg h,if_neg (mt beq_iff_eq.mp h)]
    exact ⟨p,err,f⟩

end Discv5.Step.X86_64
