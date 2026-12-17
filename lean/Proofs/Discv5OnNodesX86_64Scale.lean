import X86.Effects
import Proofs.Discv5OnNodesX86_64ByteSteps
namespace Discv5.OnNodes.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def table (base root : Address) (s : Cpu) :=
  let t := movePC s .rcx root (sitePC base 43)
  movePC t .rax (root + s.regs.rax + 238000) (sitePC base 44)

def tableTrace (base work : Address) : List Access :=
  [readEvent base 42 (work+8) 8,event base 43]

theorem table_run {initial s : Cpu} {work root : Address}
    (entry : SaveEntry initial) (cur : Cursor initial 42 s)
    (arg : s.regs.r15 = work) (word : s.mem.readSize .q (work+8) = root) :
    Replay initial.rip (continuation initial) s (tableTrace initial.rip work) (table initial.rip root s) ∧
      Cursor initial 44 (table initial.rip root s) := by
  have load := cur.loadAt (j := 43) entry .rcx .r15 8 4 rfl rfl
  dsimp only at load
  rw [show s.regs.get .r15 = work from arg,word] at load
  let t := movePC s .rcx root (sitePC initial.rip 43)
  have op : instructionAt 43 = ⟨.lea .q .rax {base := some .rcx, index := some .rax, scale := .s1, disp := 238000},8⟩ := rfl
  have stepEq : step (instructionAt 43) t = table initial.rip root s := by
    rw [op,step_lea .q .rax _ load.2.live rfl]
    simp [table,movePC,Ea.offset,Regs.get,Regs.set,Scale.toVal,Value.writeView_q,
      site_add initial.rip 43 44 8#64 (by decide)]
  have obs : observe t (instructionAt 43) = event initial.rip 43 := by
    unfold event
    rw [op]
    rfl
  have ct : Cursor initial 43 t := load.2
  refine ⟨load.1.append (ct.instruction entry stepEq obs),?_,?_,?_⟩
  · simp only [table,movePC]
  · simp only [table,movePC,cur.live]
  · simp only [table,movePC,cur.image]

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
  {s with rip := sitePC base 42, regs := s.regs.set .rax (slotOffset j), flags, oracle}

private theorem scaled_index : ∀ j : Fin 4,
    (Value.imulPair .q (BitVec.ofNat 64 j.val) 1848#64).1 = slotOffset j := by
  decide +kernel

theorem scale_run {initial s : Cpu} {j : Fin 4} (entry : SaveEntry initial)
    (cur : Cursor initial 41 s) (arg : s.regs.rax = BitVec.ofNat 64 j.val) :
    Replay initial.rip (continuation initial) s [event initial.rip 41]
      (scaled initial.rip j s) ∧ Cursor initial 42 (scaled initial.rip j s) := by
  have op : instructionAt 41 = ⟨.imulr .q .rax (.reg .rax) (some 1848),7⟩ := rfl
  refine ⟨cur.instruction entry ?_ ?_,rfl,cur.live,cur.image⟩
  · rw [op,step_imulr .q .rax (.reg .rax) (some 1848) cur.live (by decide) rfl,cur.pc,
      site_add _ 41 42 _ rfl]
    simp only [Cpu.readOperand,Cpu.getReg,Regs.get,Value.trunc,
      show Size.mask .q = BitVec.allOnes 64 from rfl,
      Bool.false_eq_true,if_false,BitVec.and_allOnes,Value.writeView_q,scaled]
    rw [arg,show (1848 : Address) = 1848#64 from rfl,scaled_index]
  · unfold event
    rw [op]
    exact congrArg (fun p => (⟨p,7,none,none⟩ : Access)) cur.pc

theorem located {s : Cpu} {j : Fin 4} (base root : Address) (idx : s.regs.rax = slotOffset j) :
    (table base root s).regs.rax = root + BitVec.ofNat 64 (238000+1848*j.val) := by
  change root + s.regs.rax + 238000 = _
  rw [idx,← address_sum,BitVec.add_assoc,BitVec.add_comm (slotOffset j),← BitVec.add_assoc]
end Discv5.OnNodes.X86_64
