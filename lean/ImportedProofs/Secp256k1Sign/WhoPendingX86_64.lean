import ImportedProofs.Secp256k1Sign.WhoBranchX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move move_effect)

set_option maxHeartbeats 5500000
set_option maxRecDepth 46000

def compareMarker : Instr := ⟨.bin .cmp .b (.mem (fromReg .rbx 124)) (.imm 1),4⟩
def pendingTest : List Instr := [move .rbx .rax,compareMarker,⟨.jcc .ne 542,6⟩]

theorem pending_decoded (l : LinkLayout) : block l (.test .pending) = pendingTest := rfl

def marker (s : Cpu) := s.mem.readSize .b (s.regs.rbx + 124)

def tested (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .b (marker s) 1 s.flags, rip := s.rip + 4}

theorem compare_effect (s : Cpu) (live : s.ms = none) : step compareMarker s = tested s := by
  simp [compareMarker,step,Cpu.stopped,live,Cpu.readOperand,Ea.addr,Ea.offset,fromReg,Regs.get,
    tested,marker,Cpu.setFlags,Cpu.setRip,Cpu.readMem,wellFormed2,Operand.locked,Operand.isMem]
  rfl

theorem pending_check (s : Cpu) (base : Val) (live : s.ms = none) (pc : s.rip = base + 38)
    (target : canonical (base + 593) = true) :
    let t := execute pendingTest s
    t.rip = base + (if s.mem.read (s.regs.rax + 124) = 1#8 then 51 else 593) ∧
    t.mem = s.mem ∧ t.ms = none ∧ t.regs.rbx = s.regs.rax ∧ t.regs.r15 = s.regs.r15 ∧
    t.regs.rsp = s.regs.rsp ∧ t.flags.df = s.flags.df := by
  let u := step (move .rbx .rax) s
  have val : u.regs.rbx = s.regs.rax ∧ u.mem = s.mem ∧ u.ms = none ∧
      u.regs.r15 = s.regs.r15 ∧ u.regs.rsp = s.regs.rsp ∧ u.flags.df = s.flags.df ∧
      u.rip = s.rip + 3 := by
    unfold u
    rw [move_effect _ _ _ live]
    exact ⟨rfl,rfl,live,rfl,rfl,rfl,rfl⟩
  obtain ⟨rbx,mem,ok,r15,rsp,df,rip⟩ := val
  have cond : Cc.ne.eval (tested u).flags = decide (s.mem.read (s.regs.rax + 124) ≠ 1#8) := by
    change (!(Value.trunc .b (Value.trunc .b (marker u - 1#64)) == 0#64)) = _
    unfold marker
    rw [rbx,mem]
    have read : ∀ a, s.mem.readSize .b a = (s.mem.read a).zeroExtend 64 := by
      intro a
      simp [Mem.readSize,Mem.readN,Size.bytes,BitVec.zeroExtend]
    rw [read]
    simp [Value.trunc,Size.mask]
    have eq : ∀ x : BitVec 8,
        (x.zeroExtend 64 - 1#64 &&& 255#64 &&& 255#64 == 0#64) = decide (x = 1#8) := by
      decide +kernel
    exact eq (s.mem.read (s.regs.rax + 124))
  have dst : (tested u).rip + BitVec.ofNat 64 6 + 542 = base + 593 := by
    simp [tested,rip,pc,BitVec.add_assoc]
  dsimp only
  rw [show execute pendingTest s = step ⟨.jcc .ne 542,6⟩ (step compareMarker u) from rfl,
      compare_effect u ok,step_jcc .ne 542 (by exact ok) (fun _ => dst.symm ▸ target),cond]
  by_cases good : s.mem.read (s.regs.rax + 124) = 1#8
  · simp only [if_pos good,decide_eq_false (not_not.mpr good),Bool.false_eq_true,if_false]
    refine ⟨?_,mem,ok,rbx,r15,rsp,df⟩
    change (tested u).rip + 6 = _
    simp [tested,rip,pc,BitVec.add_assoc]
  · simp only [if_neg good,decide_eq_true good,if_true]
    exact ⟨dst,mem,ok,rbx,r15,rsp,df⟩

end Discv5.OnWhoareyou.X86_64
