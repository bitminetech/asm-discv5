import Proofs.Discv5HandleMessageX86_64Context
import Proofs.Discv5ENREndpointX86_64Steps

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)
open Discv5.Bucket.X86_64 (offset_in writeN_outside call_effect)

set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

def childPC (base : Address) (child : Child) := base - childOffset child

theorem Cursor.call {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (start : Cursor initial i s) (child : Child) (d : Address)
    (op : instructionAt i = ⟨.call (.rel d),5⟩)
    (edge : BitVec.ofNat 64 offsets[i.val]! + 5#64 = BitVec.ofNat 64 offsets[j.val]!)
    (target : BitVec.ofNat 64 offsets[j.val]! + d = -childOffset child)
    (allowed : canonical (childPC initial.rip child) = true) (fixed : i.val ≠ 26 := by decide) :
    Replay initial.rip (continuation initial) s
      [⟨sitePC initial.rip i,5,none,some (s.regs.rsp-8#64,8)⟩]
      ((s.push .q (sitePC initial.rip j)).setRip (childPC initial.rip child)) := by
  have ret : s.rip + 5#64 = sitePC initial.rip j := by rw [start.pc,site_add _ i j _ edge]
  have dest : s.rip + 5#64 + d = childPC initial.rip child := by
    rw [ret,sitePC,BitVec.add_assoc,target,childPC,BitVec.sub_eq_add_neg]
  refine start.instruction entry ?_ ?_ fixed
  · rw [op,call_effect _ _ start.live (by rw [dest]; exact allowed),dest,ret]
  · rw [op]
    exact congrArg (fun a => (⟨a,5,none,some (s.regs.rsp-8#64,8)⟩ : Access)) start.pc

end Discv5.HandleMessage.X86_64
