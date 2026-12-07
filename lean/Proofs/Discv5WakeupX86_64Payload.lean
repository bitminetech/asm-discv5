import Proofs.Discv5WakeupX86_64Restore
import Proofs.Discv5WakeupX86_64Invoke

namespace Discv5.Wakeup.X86_64

open X86 Discv5.Baseline

def payloadAddress (s : Cpu) : Address := s.regs.rax + 16

def payloadTrace (base : Address) (s : Cpu) : List Access :=
  [plain base 29, plain base 30] ++
    if s.regs.rax = 0#64 then [] else [writing base 31 (payloadAddress s) 8]

theorem publish {base stop : Address} {s : Cpu} (cursor : Cursor base stop 29 s)
    (canSkip : canonical (sitePC base 32) = true) :
    ∃ t, Replay base stop s (payloadTrace base s) t ∧
      t.rip = sitePC base 32 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp ∧ t.regs.rax = s.regs.rax ∧
      t.mem = (if s.regs.rax = 0#64 then s.mem else s.mem.writeSize .q (payloadAddress s) s.regs.rbp) ∧
      SystemPreserved s t := by
  obtain ⟨test, at30, zeroFlag⟩ := cursor.testSelf (j:=30) .rax rfl rfl
  obtain ⟨jump, dest⟩ := at30.branch (j:=32) (k:=31) .e 4 2 rfl rfl rfl canSkip
  let tested := tested s .rax (sitePC base 30)
  let next : Site := if Cc.e.eval tested.flags then 32 else 31
  let t0 := tested.setRip (sitePC base next)
  change Cursor base stop next t0 at dest
  have condition : Cc.e.eval tested.flags = (s.regs.rax == 0#64) := zeroFlag
  by_cases noSpace : s.regs.rax = 0#64
  · have whereNext : next = 32 := by unfold next; rw [condition, noSpace]; rfl
    have at32 : Cursor base stop 32 t0 := whereNext ▸ dest
    exact ⟨t0, by simpa [payloadTrace, noSpace] using test.append jump, at32.pc, at32.live, rfl, rfl,
      (if_pos noSpace).symm, ⟨rfl,rfl,rfl,rfl⟩⟩
  · have whereNext : next = 31 := by unfold next; rw [condition, beq_eq_false_iff_ne.mpr noSpace]; rfl
    have at31 : Cursor base stop 31 t0 := whereNext ▸ dest
    let address := atRegister .rax 16
    let final := {t0 with mem := s.mem.writeSize .q (payloadAddress s) s.regs.rbp, rip := sitePC base 32}
    have code : instructions[(31 : Site).val]! = ⟨.mov .q (.mem address) (.reg .rbp), 4⟩ := rfl
    have whereWrite := effective t0 .rax 16 (t0.rip + BitVec.ofNat 64 4)
    have store : step instructions[(31 : Site).val]! t0 = final := by
      rw [code, step_mov_mem_reg .q address .rbp at31.live rfl, whereWrite, at31.pc, adjacent _ 31 32 4 rfl]
      simp [final, Cpu.getReg, Value.trunc_q, t0, tested, X86_64.tested, Regs.get, payloadAddress]
    have emitted := at31.one store (event:=writing base 31 (payloadAddress s) 8) (by
      unfold writing plain
      rw [code]
      simp only [observe, Discv5.Action.X86_64.observe]
      rw [whereWrite, at31.pc]
      rfl)
    exact ⟨final, by simpa [payloadTrace, noSpace] using test.append (jump.append emitted), rfl, at31.live, rfl, rfl,
      (if_neg noSpace).symm, ⟨rfl,rfl,rfl,rfl⟩⟩

end Discv5.Wakeup.X86_64
