import Proofs.Discv5RequestEndX86_64Purpose

namespace Discv5.RequestEnd.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def raised (v : BitVec 8) : Address := v.zeroExtend 64 + 1

theorem raised_nat (v : BitVec 8) : (raised v).toNat = v.toNat + 1 := by
  have := v.isLt
  rw [raised,BitVec.toNat_add,BitVec.zeroExtend,BitVec.toNat_setWidth]
  change (v.toNat % 2^64 + 1) % 2^64 = _
  omega

theorem raised_byte (v : BitVec 8) :
    (raised v).truncate 8 = BitVec.ofNat 8 (v.toNat+1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate,BitVec.toNat_setWidth,raised_nat,BitVec.toNat_ofNat]

def increment (base : Address) (v : BitVec 8) (s : Cpu) : Cpu :=
  {s with
    regs := s.regs.set .rax (raised v)
    flags := Flags.inc .d (Value.trunc .d (v.zeroExtend 64)) s.flags
    rip := sitePC base 28}

private theorem increment_value : ∀ v : BitVec 8,
    Value.writeView .d (v.zeroExtend 64) (Flags.addResult .d (Value.trunc .d (v.zeroExtend 64)) 1) =
      raised v := by
  decide +kernel

theorem increment_run {initial s : Cpu} {v : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 27 s) (arg : s.regs.rax = v.zeroExtend 64) :
    Replay initial.rip (continuation initial) s [event initial.rip 27] (increment initial.rip v s) ∧
      Cursor initial 28 (increment initial.rip v s) := by
  have op : instructionAt 27 = ⟨.un .inc .d (.reg .rax),2⟩ := rfl
  have effect : step (instructionAt 27) s = increment initial.rip v s := by
    rw [op,step_inc_reg .d .rax cur.live,cur.pc,site_add _ 27 28 _ rfl]
    simp only [increment,Cpu.getReg,Regs.get,arg,Bool.false_eq_true,if_false,increment_value]
  have obs : observe s (instructionAt 27) = event initial.rip 27 := by
    unfold event
    rw [op]
    exact congrArg (fun p => (⟨p,2,none,none⟩ : Access)) cur.pc
  exact ⟨cur.instruction entry effect obs,rfl,cur.live,cur.image⟩
end Discv5.RequestEnd.X86_64
