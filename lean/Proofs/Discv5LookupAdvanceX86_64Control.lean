import Proofs.Discv5LookupAdvanceX86_64Marker

namespace Discv5.LookupAdvance.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000


open Discv5.ChallengeFind.X86_64 (increment zeroRegister)

theorem Cursor.bump {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (start : Cursor initial i s) (r : GPR) (op : instructionAt i = ⟨.un .inc .q (.reg r), 3⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + 3#64 = BitVec.ofNat 64 offsets[j.val]!) :
    let t := increment s r (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ Cursor initial j t := by
  have effect : step (instructionAt i) s = increment s r (sitePC initial.rip j) := by
    rw [op,step_inc_reg .q r start.live,start.pc,site_add _ i j 3#64 next]
    simp [increment,Cpu.getReg,Flags.addResult,Value.writeView_q]
  have observation : observe s (instructionAt i) = event initial.rip i := by
    unfold event
    rw [op]
    exact congrArg (fun p => (⟨p,3,none,none⟩ : Access)) start.pc
  exact ⟨start.instruction entry effect observation,rfl,start.live,start.image⟩

theorem Cursor.jumpAt {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (start : Cursor initial i s) (disp : Address) (op : instructionAt i = ⟨.jmp (.rel disp), 2⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + (2#64 + disp) = BitVec.ofNat 64 offsets[j.val]!)
    (valid : canonical (sitePC initial.rip j) = true) :
    let t := s.setRip (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ Cursor initial j t := by
  have effect : step (instructionAt i) s = s.setRip (sitePC initial.rip j) := by
    have eq : s.rip + BitVec.ofNat 64 2 + disp = sitePC initial.rip j := by
      rw [start.pc, BitVec.add_assoc, site_add _ i j _ next]
    rw [op,step_jmp_rel disp start.live (by rw [eq]; exact valid),eq]
    rfl
  have observation : observe s (instructionAt i) = event initial.rip i := by
    unfold event
    rw [op]
    exact congrArg (fun p => (⟨p,2,none,none⟩ : Access)) start.pc
  exact ⟨start.instruction entry effect observation,rfl,start.live,start.image⟩

end Discv5.LookupAdvance.X86_64
