import Proofs.Discv5HandleMessageX86_64Saved
import Proofs.Discv5ChallengeFindX86_64Expiry
import X86.Theorems

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

def movePC (s : Cpu) (dst : GPR) (value pc : Address) : Cpu :=
  {s with regs := s.regs.set dst value, rip := pc}

def event (base : Address) (i : Site) : Access :=
  ⟨sitePC base i, (instructionAt i).len, none, none⟩

theorem Cursor.moveAt {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (start : Cursor initial i s) (dst src : GPR) (len : Nat)
    (op : instructionAt i = ⟨.mov .q (.reg dst) (.reg src), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) (fixed : i.val ≠ 26 := by decide) :
    let t := movePC s dst (s.regs.get src) (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ Cursor initial j t := by
  let t := movePC s dst (s.regs.get src) (sitePC initial.rip j)
  have effect : step (instructionAt i) s = t := by
    rw [op, step_mov_reg_reg .q dst src start.live, start.pc, site_add _ i j _ next]
    simp [t, movePC, Value.writeView_q, Cpu.getReg]
  have observation : observe s (instructionAt i) = event initial.rip i := by
    unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, len, none, none⟩ : Access)) start.pc
  exact ⟨start.instruction entry effect observation fixed,rfl,start.live,start.image⟩

end Discv5.HandleMessage.X86_64
