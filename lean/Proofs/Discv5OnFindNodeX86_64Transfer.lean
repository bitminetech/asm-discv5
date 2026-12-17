import Proofs.Discv5OnFindNodeX86_64Compare

namespace Discv5.OnFindNode.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000


theorem Cursor.jumpAt {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (start : Cursor initial i s) (len : Nat) (disp : Address) (op : instructionAt i = ⟨.jmp (.rel disp), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + (BitVec.ofNat 64 len + disp) = BitVec.ofNat 64 offsets[j.val]!)
    (valid : canonical (sitePC initial.rip j) = true) :
    let t := s.setRip (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ Cursor initial j t := by
  have effect : step (instructionAt i) s = s.setRip (sitePC initial.rip j) := by
    have eq : s.rip + BitVec.ofNat 64 len + disp = sitePC initial.rip j := by
      rw [start.pc, BitVec.add_assoc, site_add _ i j _ next]
    rw [op,step_jmp_rel disp start.live (by rw [eq]; exact valid),eq]
    rfl
  have observation : observe s (instructionAt i) = event initial.rip i := by
    unfold event
    rw [op]
    exact congrArg (fun p => (⟨p,len,none,none⟩ : Access)) start.pc
  exact ⟨start.instruction entry effect observation,rfl,start.live,start.image⟩

open Discv5.ChallengeFind.X86_64 (increment)

theorem Cursor.incAt {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (start : Cursor initial i s) (r : GPR) (len : Nat) (op : instructionAt i = ⟨.un .inc .q (.reg r), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let t := increment s r (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ Cursor initial j t := by
  refine ⟨start.instruction entry ?_ ?_,rfl,start.live,start.image⟩
  · rw [op, step_inc_reg .q r start.live, start.pc, site_add _ i j _ next]
    simp [increment, Cpu.getReg, Flags.addResult, Value.writeView_q]
  · unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, len, none, none⟩ : Access)) start.pc

end Discv5.OnFindNode.X86_64
