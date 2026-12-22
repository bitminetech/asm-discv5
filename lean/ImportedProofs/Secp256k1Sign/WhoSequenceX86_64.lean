import ImportedProofs.Secp256k1Sign.WhoPendingX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)

set_option maxRecDepth 36000
set_option maxHeartbeats 3100000

def compareSequence : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem (fromReg .rbp 104)),4⟩
def sequenceTest : List Instr := [compareSequence,⟨.jcc .ae 35,2⟩]

theorem sequence_decoded (l : LinkLayout) :
    (block l (.test .attach)).drop 5 = sequenceTest := rfl

def compared (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax (s.mem.readSize .q (s.regs.rbp + 104)) s.flags
          rip := s.rip + 4}

theorem sequence_check (s : Cpu) (base : Val) (live : s.ms = none) (pc : s.rip = base + 414)
    (target : canonical (base + 455) = true) :
    let t := execute sequenceTest s
    t.rip = base + (if s.regs.rax.toNat < (s.mem.readSize .q (s.regs.rbp + 104)).toNat then 420 else 455) ∧
    t.mem = s.mem ∧ t.ms = none ∧ t.regs = s.regs ∧ t.flags.df = s.flags.df := by
  have mask (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  have cmp : step compareSequence s = compared s := by
    simp [compareSequence,step,Cpu.stopped,live,Cpu.readOperand,Cpu.getReg,Value.trunc,Size.mask,mask,
      Ea.addr,Ea.offset,Regs.get,fromReg,compared,Cpu.setFlags,Cpu.setRip,Cpu.readMem,
      wellFormed2,Operand.locked,Operand.isMem]
  let val := (s.mem.readSize .q (s.regs.rbp + 104)).toNat
  have cond : Cc.ae.eval (compared s).flags = decide (val ≤ s.regs.rax.toNat) := by
    change (!(Flags.sub .q s.regs.rax (s.mem.readSize .q (s.regs.rbp + 104)) s.flags).cf) = _
    apply Bool.eq_iff_iff.mpr
    simp [Flags.sub,Flags.subCF,Value.uval,Value.trunc,Size.mask,mask,val]
  have dst : (compared s).rip + BitVec.ofNat 64 2 + 35 = base + 455 := by
    simp [compared,pc,BitVec.add_assoc]
  simp only [execute,sequenceTest,List.foldl_cons,List.foldl_nil]
  rw [cmp,step_jcc .ae 35 (by exact live) (fun _ => dst.symm ▸ target),cond]
  by_cases lt : s.regs.rax.toNat < val
  · rw [if_neg (by simp [Nat.not_le.mpr lt]),if_pos lt]
    refine ⟨?_,rfl,live,rfl,rfl⟩
    change (compared s).rip + 2 = _
    simp [compared,pc,BitVec.add_assoc]
  · rw [if_pos (decide_eq_true (Nat.le_of_not_lt lt)),if_neg lt]
    exact ⟨dst,rfl,live,rfl,rfl⟩

end Discv5.OnWhoareyou.X86_64
