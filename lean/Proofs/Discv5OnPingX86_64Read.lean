import Proofs.Discv5OnPingX86_64Calls

namespace Discv5.OnPing.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

theorem Cursor.readAt {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (cur : Cursor initial i s) (dst src : GPR) (len : Nat) (off origin value : Address)
    (op : instructionAt i = ⟨.mov .q (.reg dst) (.mem (relative src off)), len⟩)
    (edge : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!)
    (arg : s.regs.get src = origin) (word : s.mem.readSize .q (origin+off) = value) :
    let t := movePC s dst value (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip i,len,some (origin+off,8),none⟩] t ∧
    Cursor initial j t := by
  have addr : (relative src off).addr s (s.rip + BitVec.ofNat 64 len) = origin + off := by
    simp [relative,Ea.addr,Ea.offset,arg]
  have effect : step (instructionAt i) s = movePC s dst value (sitePC initial.rip j) := by
    rw [op,step_mov_reg_mem .q dst _ cur.live rfl,addr,word,cur.pc,site_add _ i j _ edge]
    simp [movePC, Value.writeView_q]
  have obs : observe s (instructionAt i) = ⟨sitePC initial.rip i,len,some (origin+off,8),none⟩ := by
    rw [op]
    change (⟨s.rip,len,some ((relative src off).addr s (s.rip + BitVec.ofNat 64 len),8),none⟩ : Access) = _
    rw [addr,cur.pc]
  exact ⟨cur.instruction entry effect obs,rfl,cur.live,cur.image⟩

end Discv5.OnPing.X86_64
