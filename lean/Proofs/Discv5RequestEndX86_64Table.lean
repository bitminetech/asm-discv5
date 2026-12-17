import Proofs.Discv5RequestEndX86_64Active

namespace Discv5.RequestEnd.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def table (base root : Address) (s : Cpu) :=
  let t := movePC s .r13 root (sitePC base 44)
  movePC t .r13 (root + s.regs.rax + 238000) (sitePC base 45)

def tableTrace (base work : Address) : List Access :=
  [readEvent base 43 (work+8) 8,event base 44]

theorem table_run {initial s : Cpu} {work root : Address}
    (entry : SaveEntry initial) (cur : Cursor initial 43 s)
    (arg : s.regs.r15 = work) (word : s.mem.readSize .q (work+8) = root) :
    Replay initial.rip (continuation initial) s (tableTrace initial.rip work) (table initial.rip root s) ∧
      Cursor initial 45 (table initial.rip root s) := by
  have load := cur.loadAt (j := 44) entry .r13 .r15 8 4 rfl rfl
  dsimp only at load
  rw [show s.regs.get .r15 = work from arg,word] at load
  let t := movePC s .r13 root (sitePC initial.rip 44)
  have op : instructionAt 44 = ⟨.lea .q .r13 {base := some .r13, index := some .rax, scale := .s1, disp := 238000},8⟩ := rfl
  have stepEq : step (instructionAt 44) t = table initial.rip root s := by
    rw [op,step_lea .q .r13 _ load.2.live rfl]
    simp [table,movePC,Ea.offset,Regs.get,Regs.set,Scale.toVal,Value.writeView_q,
      site_add initial.rip 44 45 8#64 (by decide)]
  have obs : observe t (instructionAt 44) = event initial.rip 44 := by
    unfold event
    rw [op]
    rfl
  have ct : Cursor initial 44 t := load.2
  refine ⟨load.1.append (ct.instruction entry stepEq obs),?_,?_,?_⟩
  · simp only [table,movePC]
  · simp only [table,movePC,cur.live]
  · simp only [table,movePC,cur.image]

end Discv5.RequestEnd.X86_64
