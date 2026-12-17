import X86.Effects
import Proofs.Discv5RequestEndX86_64Liveness

namespace Discv5.RequestEnd.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def slotOffset (j : Fin 4) : Address := BitVec.ofNat 64 (1848*j.val)

theorem address_sum (root : Address) (j : Fin 4) :
    root + 238000 + slotOffset j = root + BitVec.ofNat 64 (238000+1848*j.val) := by
  rw [slotOffset,BitVec.ofNat_add,← BitVec.add_assoc]
  rfl

def scaled (base : Address) (j : Fin 4) (s : Cpu) : Cpu :=
  let n := s.oracle.cursor
  let flags := Flags.mulFlags (Value.imulOverflow .q s.regs.rax 1848#64)
    (s.oracle.bits n) (s.oracle.bits (n+1)) (s.oracle.bits (n+2)) (s.oracle.bits (n+3)) s.flags
  let oracle := {s.oracle with cursor := n+4}
  {s with rip := sitePC base 43, regs := s.regs.set .rax (slotOffset j), flags, oracle}

private theorem scaled_index : ∀ j : Fin 4,
    (Value.imulPair .q (BitVec.ofNat 64 j.val) 1848#64).1 = slotOffset j := by
  decide +kernel

theorem scale_run {initial s : Cpu} {j : Fin 4} (entry : SaveEntry initial)
    (cur : Cursor initial 42 s) (arg : s.regs.rax = BitVec.ofNat 64 j.val) :
    Replay initial.rip (continuation initial) s [event initial.rip 42]
      (scaled initial.rip j s) ∧ Cursor initial 43 (scaled initial.rip j s) := by
  have op : instructionAt 42 = ⟨.imulr .q .rax (.reg .rax) (some 1848),7⟩ := rfl
  refine ⟨cur.instruction entry ?_ ?_,rfl,cur.live,cur.image⟩
  · rw [op,step_imulr .q .rax (.reg .rax) (some 1848) cur.live (by decide) rfl,cur.pc,
      site_add _ 42 43 _ rfl]
    simp only [Cpu.readOperand,Cpu.getReg,Regs.get,Value.trunc,
      show Size.mask .q = BitVec.allOnes 64 from rfl,
      Bool.false_eq_true,if_false,BitVec.and_allOnes,Value.writeView_q,scaled]
    rw [arg,show (1848 : Address) = 1848#64 from rfl,scaled_index]
  · unfold event
    rw [op]
    exact congrArg (fun p => (⟨p,7,none,none⟩ : Access)) cur.pc

theorem located {s : Cpu} {j : Fin 4} (base root : Address) (idx : s.regs.rax = slotOffset j) :
    (table base root s).regs.r13 = root + BitVec.ofNat 64 (238000+1848*j.val) := by
  change root + s.regs.rax + 238000 = _
  rw [idx,← address_sum,BitVec.add_assoc,BitVec.add_comm (slotOffset j),← BitVec.add_assoc]
end Discv5.RequestEnd.X86_64
