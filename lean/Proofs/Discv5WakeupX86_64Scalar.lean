import Proofs.Discv5WakeupX86_64Step
import Proofs.Discv5BucketX86_64Execute

namespace Discv5.Wakeup.X86_64

open X86 Discv5.Baseline

def comparison (s : Cpu) (left right pc : Address) : Cpu :=
  {s with flags := Flags.sub .q left right s.flags, rip := pc}

def chooseEarlier (candidate current : Address) : Address :=
  if candidate.toNat < current.toNat then candidate else current

theorem carry (left right : Address) (flags : Flags) :
    (Flags.sub .q left right flags).cf = decide (left.toNat < right.toNat) := by
  have mask (x : Address) : x &&& 0xffffffffffffffff#64 = x := BitVec.and_allOnes
  simp [Flags.sub, Flags.subCF, Value.uval, Value.trunc, Size.mask, mask]

theorem Cursor.minimum {base stop : Address} {s : Cpu} {i j k : Site}
    (cursor : Cursor base stop i s)
    (cmp : instructions[i.val]! = ⟨.bin .cmp .q (.reg .rax) (.reg .rbp), 3⟩)
    (cmov : instructions[j.val]! = ⟨.cmov .b .q .rbp (.reg .rax), 4⟩)
    (stride1 : offsets[i.val]! + 3 = offsets[j.val]!) (stride2 : offsets[j.val]! + 4 = offsets[k.val]!) :
    let t := update (comparison s s.regs.rax s.regs.rbp (sitePC base j)) .rbp
      (chooseEarlier s.regs.rax s.regs.rbp) (sitePC base k)
    Replay base stop s [plain base i, plain base j] t ∧ Cursor base stop k t := by
  let u := comparison s s.regs.rax s.regs.rbp (sitePC base j)
  have first : step instructions[i.val]! s = u := by
    rw [cmp, step_cmp_reg_reg .q .rax .rbp cursor.live, cursor.pc, adjacent _ i j 3 stride1]
    simp [u, comparison, Cpu.getReg, Regs.get]
  have c : Cursor base stop j u := cursor.advance rfl rfl rfl
  let t := update u .rbp (chooseEarlier s.regs.rax s.regs.rbp) (sitePC base k)
  have condition : Cc.b.eval u.flags = decide (s.regs.rax.toNat < s.regs.rbp.toNat) :=
    carry _ _ _
  have second : step instructions[j.val]! u = t := by
    rw [cmov]
    change (if u.stopped then u else
      (u.setReg .q .rbp (if Cc.b.eval u.flags then u.getReg .q .rax else u.getReg .q .rbp)).setRip
        (u.rip + 4#64)) = _
    simp only [Cpu.stopped, c.live, Option.isSome_none, Bool.false_eq_true, if_false]
    rw [condition, c.pc, adjacent _ j k 4 stride2]
    simp [t, update, chooseEarlier, u, comparison, Cpu.getReg, Cpu.setReg, Cpu.setRip, Regs.get,
      Value.writeView_q]
  have a := cursor.one first (event:=plain base i)
    (by simp [plain, cmp, observe, Discv5.Action.X86_64.observe, cursor.pc])
  have b := c.one second (event:=plain base j)
    (by simp [plain, cmov, observe, Discv5.Action.X86_64.observe, c.pc])
  exact ⟨a.append b, c.advance rfl rfl rfl⟩

theorem sub_zf (a b : Address) (flags : Flags) : (Flags.sub .q a b flags).zf = (a == b) := by
  change (Value.trunc .q (Value.trunc .q (a - b)) == 0#64) = (a == b)
  simp only [Value.trunc, show Size.mask .q = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h
    exact (by simpa [h] using (BitVec.sub_add_cancel a b).symm)
  · intro h
    simp [h]

def decRegister (s : Cpu) (r : GPR) (pc : Address) : Cpu :=
  {s with
    regs := s.regs.set r (s.regs.get r - 1#64),
    flags := Flags.dec .q (s.regs.get r) s.flags, rip := pc}

theorem Cursor.decrement {base stop : Address} {s : Cpu} {i j : Site} (cursor : Cursor base stop i s)
    (r : GPR) (code : instructions[i.val]! = ⟨.un .dec .q (.reg r), 3⟩)
    (next : offsets[i.val]! + 3 = offsets[j.val]!) :
    let t := decRegister s r (sitePC base j)
    Replay base stop s [plain base i] t ∧ Cursor base stop j t ∧
      t.flags.zf = (s.regs.get r == 1#64) := by
  have effect : step instructions[i.val]! s = decRegister s r (sitePC base j) := by
    rw [code, step_dec_reg .q r cursor.live, cursor.pc, adjacent _ i j 3 next]
    simp [decRegister, Cpu.getReg, Flags.subResult, Value.writeView_q]
  refine ⟨cursor.one effect ?_, cursor.advance rfl rfl rfl, sub_zf _ _ _⟩
  simp [plain, code, observe, Discv5.Action.X86_64.observe, cursor.pc]

def incremented (s : Cpu) (r : GPR) (value pc : Address) : Cpu :=
  {s with
    regs := s.regs.set r (s.regs.get r + value),
    flags := Flags.add .q (s.regs.get r) value s.flags, rip := pc}

theorem Cursor.addImmediate {base stop : Address} {s : Cpu} {i j : Site}
    (cursor : Cursor base stop i s) (r : GPR) (value : Address) (len : Nat)
    (code : instructions[i.val]! = ⟨.bin .add .q (.reg r) (.imm value), len⟩)
    (next : offsets[i.val]! + len = offsets[j.val]!) :
    let t := incremented s r value (sitePC base j)
    Replay base stop s [plain base i] t ∧ Cursor base stop j t := by
  have effect : step instructions[i.val]! s = incremented s r value (sitePC base j) := by
    rw [code, Discv5.Bucket.X86_64.immediate_add _ _ _ _ cursor.live, cursor.pc, adjacent _ i j len next]
    simp [incremented, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Value.writeView_q]
  refine ⟨cursor.one effect ?_, cursor.advance rfl rfl rfl⟩
  simp [plain, code, observe, Discv5.Action.X86_64.observe, cursor.pc]

def tested (s : Cpu) (r : GPR) (pc : Address) : Cpu :=
  {s with
    flags := Flags.logic .q (s.regs.get r) (s.oracle.bits s.oracle.cursor) s.flags,
    oracle := {s.oracle with cursor := s.oracle.cursor + 1}, rip := pc}

theorem Cursor.testSelf {base stop : Address} {s : Cpu} {i j : Site}
    (cursor : Cursor base stop i s) (r : GPR)
    (code : instructions[i.val]! = ⟨.bin .test .q (.reg r) (.reg r), 3⟩)
    (next : offsets[i.val]! + 3 = offsets[j.val]!) :
    let t := tested s r (sitePC base j)
    Replay base stop s [plain base i] t ∧ Cursor base stop j t ∧
      t.flags.zf = (s.regs.get r == 0#64) := by
  have effect : step instructions[i.val]! s = tested s r (sitePC base j) := by
    rw [code, step_test_reg_reg .q r r cursor.live, cursor.pc, adjacent _ i j 3 next]
    simp [tested, Cpu.getReg]
  refine ⟨cursor.one effect ?_, cursor.advance rfl rfl rfl, ?_⟩
  · simp [plain, code, observe, Discv5.Action.X86_64.observe, cursor.pc]
  · simp [tested, Flags.logic, Flags.fromResult, Value.isZero]

end Discv5.Wakeup.X86_64
