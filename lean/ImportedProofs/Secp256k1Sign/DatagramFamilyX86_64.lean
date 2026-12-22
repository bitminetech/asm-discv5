import ImportedProofs.Secp256k1Sign.DatagramOpenX86_64

namespace Discv5.OnDatagram.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move move_effect)

set_option maxHeartbeats 12000000
set_option maxRecDepth 36000

def familyWord (s : Cpu) := s.mem.readSize .q (s.regs.r15 + 40)
def compareEvent : Instr := ⟨.bin .cmp .q (.mem (fromReg .r15 40)) (.imm 4),5⟩
def familyTest : List Instr := [compareEvent,⟨.jcc .ne 16,2⟩]
theorem family_decoded (l : LinkLayout) : block l .family = familyTest := rfl

def tested (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (familyWord s) 4 s.flags, rip := s.rip + 5}

theorem compare_effect (s : Cpu) (live : s.ms = none) : step compareEvent s = tested s := by
  simp [compareEvent,step,Cpu.stopped,live,Cpu.readOperand,Value.trunc_q,
    Ea.addr,Ea.offset,fromReg,Regs.get,tested,familyWord,Cpu.setFlags,Cpu.setRip,Cpu.readMem,
    wellFormed2,Operand.locked,Operand.isMem]

theorem family_effect (s : Cpu) (base : Val) (pc : s.rip = base + 38) (live : s.ms = none)
    (target : canonical (base + 61) = true) :
    let t := execute familyTest s
    t.rip = base + (if familyWord s = 4#64 then 45 else 61) ∧
    t.mem = s.mem ∧ t.ms = none ∧ t.regs = s.regs ∧ t.flags.df = s.flags.df := by
  have cond : Cc.ne.eval (tested s).flags = decide (familyWord s ≠ 4#64) := by
    change (!(Value.trunc .q (Value.trunc .q (familyWord s - 4#64)) == 0#64)) = _
    simp only [Value.trunc_q]
    generalize familyWord s = v
    have eq : v - 4#64 = 0#64 ↔ v = 4#64 := by
      constructor
      · intro h
        simpa [h] using (BitVec.sub_add_cancel v 4#64).symm
      · intro h
        simp [h]
    apply Bool.eq_iff_iff.mpr
    simp [eq]
  have dst : (tested s).rip + BitVec.ofNat 64 2 + 16 = base + 61 := by
    simp [tested,pc,BitVec.add_assoc]
  simp only [execute,familyTest,List.foldl_cons,List.foldl_nil]
  rw [compare_effect s live,step_jcc .ne 16 (by exact live) (fun _ => dst.symm ▸ target),cond]
  by_cases good : familyWord s = 4#64
  · simp only [if_pos good,decide_eq_false (not_not.mpr good),Bool.false_eq_true,if_false]
    refine ⟨?_,rfl,live,rfl,rfl⟩
    change (tested s).rip + 2 = _
    simp [tested,pc,BitVec.add_assoc]
  · simp only [if_neg good,decide_eq_true good,if_true]
    exact ⟨dst,rfl,live,rfl,rfl⟩

end Discv5.OnDatagram.X86_64
