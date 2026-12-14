import ImportedProofs.Discv5ENRDecode.X86Block

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)

def testStatus : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩

def afterTest (s : Cpu) : Cpu :=
  {s with flags := Flags.logic .q (s.regs.get .rax) s.oracle.draw.1 s.flags
          oracle := s.oracle.draw.2
          rip := s.rip + 3#64}

theorem test_effect (s : Cpu) (live : s.ms = none) : step testStatus s = afterTest s := by
  simp [testStatus, afterTest, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Operand.locked, Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Value.trunc_q]

def wireCount (s : Cpu) : Val := s.mem.readSize .q (s.regs.get .rbx + 16#64)

def countLoaded (s : Cpu) : Cpu :=
  {s with regs := s.regs.set .rax (wireCount s), rip := s.rip + 4#64}

def zeroChecked (s : Cpu) : Cpu :=
  {afterTest (countLoaded s) with
    rip := if wireCount s = 0 then s.rip + 1103#64 else s.rip + 13#64}

theorem zero_checked (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 1103#64) = true) :
    execute Block.at55.ops s = zeroChecked s := by
  have load : step ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 16}), 4⟩ s =
      countLoaded s := by
    rw [step_mov_reg_mem _ _ _ live rfl]
    simp [countLoaded, wireCount, Ea.addr, Ea.offset, Value.writeView_q]
  simp only [Block.ops, execute, List.foldl_cons, List.foldl_nil]
  have effect := test_effect (countLoaded s) live
  unfold testStatus at effect
  rw [load, effect, step_jcc _ _ (by exact live) (by
    intro _
    change canonical (s.rip + 4#64 + 3#64 + 6#64 + 1090#64) = true
    simp only [BitVec.add_assoc]
    exact target)]
  simp [zeroChecked, afterTest, countLoaded, Cc.eval, Flags.logic, Flags.fromResult,
    Value.isZero, Value.trunc_q, Regs.get_set_same, BitVec.add_assoc]

theorem above (u v : Val) :
    Cc.a.eval (Flags.sub .q u v default) = true ↔ v.toNat < u.toNat := by
  have eq : u - v = 0#64 ↔ u = v := by bv_omega
  simp [Cc.eval, Flags.sub, Flags.subCF, Flags.subResult, Flags.fromResult, Value.uval,
    Value.isZero, Value.trunc_q, eq, ← BitVec.toNat_inj]
  omega

def maxChecked (s : Cpu) : Cpu :=
  {s with
    flags := Flags.sub .q (s.regs.get .rax) 300#64 s.flags
    rip := if 300 < (s.regs.get .rax).toNat then s.rip + 1090#64 else s.rip + 12#64}

theorem max_checked (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 1090#64) = true) :
    execute Block.at68.ops s = maxChecked s := by
  simp only [Block.ops, execute, List.foldl_cons, List.foldl_nil]
  rw [step_cmp_reg_imm _ _ _ live, step_jcc _ _ (by exact live) (by
    intro _
    change canonical (s.rip + 6#64 + 6#64 + 1078#64) = true
    simp only [BitVec.add_assoc]
    exact target)]
  have branch : Cc.a.eval (Flags.sub .q (s.regs.get .rax) 300 s.flags) = true ↔
      300 < (s.regs.get .rax).toNat := above _ 300#64
  simp only [maxChecked, Cpu.getReg, Value.trunc_q, BitVec.add_assoc, Bool.false_eq_true, if_false]
  simp only [branch]
  rfl

end Discv5.ENRDecode.X86_64
