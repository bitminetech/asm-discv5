import Proofs.Discv5NodesSendX86_64Advance

namespace Discv5.NodesSend.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def cell (work lo : Address) := work + 13408#64 + (lo <<< 3)
def readTrace (base work lo : Address) : List Access :=
  [⟨sitePC base 23,8,some (cell work lo,8),none⟩]
def picked (base value : Address) (s : Cpu) := movePC s .rsi value (sitePC base 24)

theorem read_run {initial s : Cpu} {work lo value : Address}
    (entry : SaveEntry initial) (cur : Cursor initial 23 s)
    (arg : s.regs.r15 = work) (idx : s.regs.rbx = lo)
    (word : s.mem.readSize .q (cell work lo) = value) :
    Replay initial.rip (continuation initial) s (readTrace initial.rip work lo) (picked initial.rip value s) ∧
      Cursor initial 24 (picked initial.rip value s) := by
  let ea : Ea := {base := some .r15, index := some .rbx, scale := .s8, disp := 13408}
  have op : instructionAt 23 = ⟨.mov .q (.reg .rsi) (.mem ea),8⟩ := rfl
  have addr : ea.addr s (s.rip + BitVec.ofNat 64 8) = cell work lo := by
    simp [ea,Ea.addr,Ea.offset,Regs.get,arg,idx,cell]
    rw [BitVec.shiftLeft_eq_mul_twoPow,BitVec.add_assoc,BitVec.add_comm _ 13408#64,← BitVec.add_assoc]
    rfl
  have effect : step (instructionAt 23) s = picked initial.rip value s := by
    rw [op,step_mov_reg_mem .q .rsi _ cur.live rfl,addr,word,cur.pc,site_add _ 23 24 _ rfl]
    simp [picked,movePC, Value.writeView_q]
  have obs : observe s (instructionAt 23) = ⟨sitePC initial.rip 23,8,some (cell work lo,8),none⟩ := by
    rw [op]
    change (⟨s.rip,8,some (ea.addr s (s.rip + BitVec.ofNat 64 8),8),none⟩ : Access) = _
    rw [addr,cur.pc]
  exact ⟨cur.instruction entry effect obs,rfl,cur.live,cur.image⟩

end Discv5.NodesSend.X86_64
