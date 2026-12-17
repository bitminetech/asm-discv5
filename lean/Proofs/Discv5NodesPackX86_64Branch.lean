import Proofs.Discv5NodesPackX86_64Calls

namespace Discv5.NodesPack.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.ChallengeFind.X86_64 (sub_carry)

def loopTarget (lo hi : Address) : Site := if hi.toNat ≤ lo.toNat then 26 else 17
def selectTrace (base : Address) := [event base 15,event base 16]
def tested (base lo hi : Address) (s : Cpu) :=
  {s with flags := Flags.sub .q lo hi s.flags, rip := sitePC base (loopTarget lo hi)}

theorem select_run {initial s : Cpu} {lo hi : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 15 s) (idx : s.regs.r13 = lo) (limit : s.regs.rbx = hi)
    (valid : canonical (sitePC initial.rip 26) = true) :
    Replay initial.rip (continuation initial) s (selectTrace initial.rip) (tested initial.rip lo hi s) ∧
    Cursor initial (loopTarget lo hi) (tested initial.rip lo hi s) := by
  let t : Cpu := {s with flags := Flags.sub .q lo hi s.flags, rip := sitePC initial.rip 16}
  have effect : step (instructionAt 15) s = t := by
    change step ⟨.bin .cmp .q (.reg .r13) (.reg .rbx),3⟩ s = _
    rw [step_cmp_reg_reg .q .r13 .rbx cur.live,cur.pc,site_add _ 15 16 _ rfl]
    unfold t
    rw [← idx,← limit]
    simp [Cpu.getReg,Regs.get]
  have obs : observe s (instructionAt 15) = event initial.rip 15 :=
    congrArg (fun pc => (⟨pc,3,none,none⟩ : Access)) cur.pc
  have r := cur.instruction entry effect obs
  have c : Cursor initial 16 t := ⟨rfl,cur.live,cur.image⟩
  have pick : Cc.ae.eval t.flags = decide (hi.toNat ≤ lo.toNat) := by
    change (!(Flags.sub .q lo hi s.flags).cf) = _
    rw [sub_carry]
    by_cases h : lo.toNat < hi.toNat
    · simp [h,Nat.not_le.mpr h]
    · simp [h,Nat.le_of_not_lt h]
  have step' : step (instructionAt 16) t = tested initial.rip lo hi s := by
    have ok (_ : Cc.ae.eval t.flags = true) : canonical (t.rip + BitVec.ofNat 64 2 + 40) = true := by
      rw [c.pc,BitVec.add_assoc,site_add _ 16 26 _ rfl]
      exact valid
    change step ⟨.jcc .ae 40,2⟩ t = t.setRip (sitePC initial.rip (loopTarget lo hi))
    rw [step_jcc .ae 40 c.live ok,pick,loopTarget]
    by_cases h : hi.toNat ≤ lo.toNat
    · rw [if_pos (by simp [h]),if_pos h,c.pc,BitVec.add_assoc,site_add _ 16 26 _ rfl]
      rfl
    · rw [if_neg (by simp [h]),if_neg h,c.pc,site_add _ 16 17 _ rfl]
      rfl
  have jump := c.instruction entry step' (show observe t (instructionAt 16) = event initial.rip 16 from rfl)
  exact ⟨r.append jump,rfl,cur.live,cur.image⟩

end Discv5.NodesPack.X86_64
