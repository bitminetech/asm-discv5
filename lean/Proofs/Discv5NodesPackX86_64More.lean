import Proofs.Discv5NodesPackX86_64Seq

namespace Discv5.NodesPack.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.ChallengeFind.X86_64 (sub_carry)

def repeatTarget (lo hi : Address) : Site := if lo.toNat < hi.toNat then 13 else 37
def repeatTrace (base : Address) := [event base 35,event base 36]
def retested (base lo hi : Address) (s : Cpu) :=
  {s with flags := Flags.sub .q lo hi s.flags, rip := sitePC base (repeatTarget lo hi)}

theorem repeat_run {initial s : Cpu} {lo hi : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 35 s) (idx : s.regs.r13 = lo) (limit : s.regs.rbx = hi)
    (valid : canonical (sitePC initial.rip 13) = true) :
    Replay initial.rip (continuation initial) s (repeatTrace initial.rip) (retested initial.rip lo hi s) ∧
    Cursor initial (repeatTarget lo hi) (retested initial.rip lo hi s) := by
  let t : Cpu := {s with flags := Flags.sub .q lo hi s.flags, rip := sitePC initial.rip 36}
  have effect : step (instructionAt 35) s = t := by
    change step ⟨.bin .cmp .q (.reg .r13) (.reg .rbx),3⟩ s = _
    rw [step_cmp_reg_reg .q .r13 .rbx cur.live,cur.pc,site_add _ 35 36 _ rfl]
    unfold t
    rw [← idx,← limit]
    simp [Cpu.getReg,Regs.get]
  have obs : observe s (instructionAt 35) = event initial.rip 35 :=
    congrArg (fun pc => (⟨pc,3,none,none⟩ : Access)) cur.pc
  have r := cur.instruction entry effect obs
  have c : Cursor initial 36 t := ⟨rfl,cur.live,cur.image⟩
  have pick : Cc.b.eval t.flags = decide (lo.toNat < hi.toNat) := by
    exact sub_carry lo hi s.flags
  have step' : step (instructionAt 36) t = retested initial.rip lo hi s := by
    have ok (_ : Cc.b.eval t.flags = true) : canonical (t.rip + BitVec.ofNat 64 2 + (-94)) = true := by
      rw [c.pc,BitVec.add_assoc,site_add _ 36 13 _ rfl]
      exact valid
    change step ⟨.jcc .b (-94),2⟩ t = t.setRip (sitePC initial.rip (repeatTarget lo hi))
    rw [step_jcc .b (-94) c.live ok,pick,repeatTarget]
    by_cases h : lo.toNat < hi.toNat
    · rw [if_pos (by simp [h]),if_pos h,c.pc,BitVec.add_assoc,site_add _ 36 13 _ rfl]
      rfl
    · rw [if_neg (by simp [h]),if_neg h,c.pc,site_add _ 36 37 _ rfl]
      rfl
  have jump := c.instruction entry step' (show observe t (instructionAt 36) = event initial.rip 36 from rfl)
  exact ⟨r.append jump,rfl,cur.live,cur.image⟩

end Discv5.NodesPack.X86_64
