import X86.Effects
import Proofs.Discv5LookupAdvanceX86_64Count

namespace Discv5.LookupAdvance.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000


def scaled (base : Address) (next : Site) (s : Cpu) (value : Address) : Cpu :=
  let n := s.oracle.cursor
  let flags := Flags.mulFlags (Value.imulOverflow .q s.regs.r12 112#64)
    (s.oracle.bits n) (s.oracle.bits (n+1)) (s.oracle.bits (n+2)) (s.oracle.bits (n+3)) s.flags
  let oracle := {s.oracle with cursor := n+4}
  {s with rip := sitePC base next, regs := s.regs.set .r13 value, flags, oracle}

theorem product (i : Fin 16) :
    (Value.imulPair .q (BitVec.ofNat 64 i.val) 112#64).1 = BitVec.ofNat 64 (i.val*112) := by
  exact (show ∀ j : Fin 16, (Value.imulPair .q (BitVec.ofNat 64 j.val) 112#64).1 =
    BitVec.ofNat 64 (j.val*112) from by decide +kernel) i

def probe (base q : Address) (v : Fin 16) (s : Cpu) :=
  let t := scaled base 24 s (BitVec.ofNat 64 (v.val*112))
  movePC t .r13 (q+BitVec.ofNat 64 (v.val*112)+56) (sitePC base 25)

def probeTrace (base : Address) := [event base 23,event base 24]

theorem probe_run {initial s : Cpu} {q : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 23 s) (v : Fin 16) (look : s.regs.rbx = q)
    (idx : s.regs.r12 = BitVec.ofNat 64 v.val) :
    Replay initial.rip (continuation initial) s (probeTrace initial.rip) (probe initial.rip q v s) ∧
      Cursor initial 25 (probe initial.rip q v s) := by
  let t := scaled initial.rip 24 s (BitVec.ofNat 64 (v.val*112))
  have op : instructionAt 23 = ⟨.imulr .q .r13 (.reg .r12) (some 112),4⟩ := rfl
  have effect : step (instructionAt 23) s = t := by
    rw [op,step_imulr .q .r13 (.reg .r12) (some 112) cur.live (by decide) rfl,cur.pc,
      site_add _ 23 24 4#64 (by decide)]
    simp only [Cpu.readOperand,Cpu.getReg,Regs.get,Value.trunc,
      show Size.mask .q = BitVec.allOnes 64 from rfl,
      Bool.false_eq_true,if_false,BitVec.and_allOnes,Value.writeView_q,t,scaled]
    rw [idx,show (112 : Address) = 112#64 from rfl,product]
  have ct : Cursor initial 24 t := ⟨rfl,cur.live,cur.image⟩
  let ea : Ea := {base := some .rbx, index := some .r13, disp := 56}
  have op' : instructionAt 24 = ⟨.lea .q .r13 ea,5⟩ := rfl
  have effect' : step (instructionAt 24) t = probe initial.rip q v s := by
    rw [op',step_lea .q .r13 ea ct.live rfl,ct.pc,site_add _ 24 25 5#64 (by decide)]
    have addr : ∀ p, ea.offset t p = q+BitVec.ofNat 64 (v.val*112)+56 := by
      intro p
      simp [ea,Ea.offset,Scale.toVal,t,scaled,Regs.get,Regs.set,look]
    rw [addr]
    simp [probe,movePC,Value.writeView_q,t]
  have a : Replay initial.rip (continuation initial) s [event initial.rip 23] t :=
    cur.instruction entry effect (congrArg (fun p => (⟨p,4,none,none⟩ : Access)) cur.pc)
  have b : Replay initial.rip (continuation initial) t [event initial.rip 24] (probe initial.rip q v s) :=
    ct.instruction entry effect' rfl
  exact ⟨a.append b,⟨rfl,cur.live,cur.image⟩⟩

def seek (base q : Address) (v : Fin 16) (s : Cpu) :=
  let t := scaled base 35 s (BitVec.ofNat 64 (v.val*112))
  movePC t .r13 (q+BitVec.ofNat 64 (v.val*112)+56) (sitePC base 36)

def seekTrace (base : Address) := [event base 34,event base 35]

theorem seek_run {initial s : Cpu} {q : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 34 s) (v : Fin 16) (look : s.regs.rbx = q)
    (idx : s.regs.r12 = BitVec.ofNat 64 v.val) :
    Replay initial.rip (continuation initial) s (seekTrace initial.rip) (seek initial.rip q v s) ∧
      Cursor initial 36 (seek initial.rip q v s) := by
  let t := scaled initial.rip 35 s (BitVec.ofNat 64 (v.val*112))
  have op : instructionAt 34 = ⟨.imulr .q .r13 (.reg .r12) (some 112),4⟩ := rfl
  have effect : step (instructionAt 34) s = t := by
    rw [op,step_imulr .q .r13 (.reg .r12) (some 112) cur.live (by decide) rfl,cur.pc,
      site_add _ 34 35 4#64 (by decide)]
    simp only [Cpu.readOperand,Cpu.getReg,Regs.get,Value.trunc,
      show Size.mask .q = BitVec.allOnes 64 from rfl,
      Bool.false_eq_true,if_false,BitVec.and_allOnes,Value.writeView_q,t,scaled]
    rw [idx,show (112 : Address) = 112#64 from rfl,product]
  have ct : Cursor initial 35 t := ⟨rfl,cur.live,cur.image⟩
  let ea : Ea := {base := some .rbx, index := some .r13, disp := 56}
  have op' : instructionAt 35 = ⟨.lea .q .r13 ea,5⟩ := rfl
  have effect' : step (instructionAt 35) t = seek initial.rip q v s := by
    rw [op',step_lea .q .r13 ea ct.live rfl,ct.pc,site_add _ 35 36 5#64 (by decide)]
    have addr : ∀ p, ea.offset t p = q+BitVec.ofNat 64 (v.val*112)+56 := by
      intro p
      simp [ea,Ea.offset,Scale.toVal,t,scaled,Regs.get,Regs.set,look]
    rw [addr]
    simp [seek,movePC,Value.writeView_q,t]
  have a : Replay initial.rip (continuation initial) s [event initial.rip 34] t :=
    cur.instruction entry effect (congrArg (fun p => (⟨p,4,none,none⟩ : Access)) cur.pc)
  have b : Replay initial.rip (continuation initial) t [event initial.rip 35] (seek initial.rip q v s) :=
    ct.instruction entry effect' rfl
  exact ⟨a.append b,⟨rfl,cur.live,cur.image⟩⟩

end Discv5.LookupAdvance.X86_64
