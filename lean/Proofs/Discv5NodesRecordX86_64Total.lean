import Proofs.Discv5NodesRecordX86_64Expand
import X86.Theorems

namespace Discv5.NodesRecord.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

def totalTarget (size : Address) : Site := if 300 < size.toNat then 96 else 24

def totalTrace (base : Address) := [event base 21,event base 22,event base 23]

def measured (s : Cpu) (base size : Address) : Cpu :=
  {s with
    regs := {s.regs with rax := size},
    flags := Flags.sub .q size 300 s.flags, rip := sitePC base (totalTarget size)}

theorem total_run {initial s : Cpu} (entry : SaveEntry initial)
    (cursor : Cursor initial 21 s) {n k : Address}
    (payload : s.regs.rcx = n) (header : s.regs.r14 = k)
    (canonicalExit : canonical (sitePC initial.rip 96) = true) :
    Replay initial.rip (continuation initial) s (totalTrace initial.rip) (measured s initial.rip (n+k)) ∧
    Cursor initial (totalTarget (n+k)) (measured s initial.rip (n+k)) := by
  let a := movePC s .rax (n+k) (sitePC initial.rip 22)
  let b := {a with flags := Flags.sub .q (n+k) 300 s.flags, rip := sitePC initial.rip 23}
  let ea : Ea := {base := some .rcx, index := some .r14, disp := 0}
  have offset : ea.offset s (s.rip + BitVec.ofNat 64 4) = n+k := by
    simp [Ea.offset,ea,Regs.get,Scale.toVal,payload,header]
  have sum : step (instructionAt 21) s = a := by
    change step ⟨.lea .q .rax ea,4⟩ s = _
    rw [step_lea .q .rax ea cursor.live rfl,offset,cursor.pc,site_add _ 21 22 _ (by decide)]
    simp [a,movePC,Value.writeView_q]
  have r21 := cursor.instruction entry sum (show observe s (instructionAt 21) = event initial.rip 21 from
    congrArg (fun p => (⟨p,4,none,none⟩ : Access)) cursor.pc)
  have ca : Cursor initial 22 a := ⟨rfl,cursor.live,cursor.image⟩
  have cmp : step (instructionAt 22) a = b := by
    change step ⟨.bin .cmp .q (.reg .rax) (.imm 300),6⟩ a =
      {a with rip := sitePC initial.rip 23, flags := Flags.sub .q (a.regs.get .rax) 300 a.flags}
    rw [step_cmp_reg_imm .q .rax 300 ca.live,ca.pc,site_add _ 22 23 _ (by decide)]
    have mask (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
    simp [Cpu.getReg,Value.trunc,Size.mask,mask]
  have r22 := ca.instruction entry cmp (show observe a (instructionAt 22) = event initial.rip 22 from rfl)
  have cb : Cursor initial 23 b := ⟨rfl,cursor.live,cursor.image⟩
  have high : Cc.a.eval b.flags = decide (300 < (n+k).toNat) :=
    ChallengeFind.X86_64.above (n+k) 300 s.flags
  have branch : step (instructionAt 23) b = measured s initial.rip (n+k) := by
    have ok (_ : Cc.a.eval b.flags = true) : canonical (b.rip + BitVec.ofNat 64 6 + 346) = true := by
      rw [cb.pc,BitVec.add_assoc,site_add _ 23 96 _ (by decide)]
      exact canonicalExit
    change step ⟨.jcc .a 346,6⟩ b = b.setRip (sitePC initial.rip (totalTarget (n+k)))
    rw [step_jcc .a 346 cb.live ok,high]
    by_cases h : 300 < (n+k).toNat
    · rw [if_pos (decide_eq_true h),totalTarget,if_pos h,cb.pc,BitVec.add_assoc,site_add _ 23 96 _ (by decide)]
      rfl
    · rw [if_neg (fun yes => h (of_decide_eq_true yes)),totalTarget,if_neg h,cb.pc,site_add _ 23 24 _ (by decide)]
      rfl
  have r23 := cb.instruction entry branch (show observe b (instructionAt 23) = event initial.rip 23 from rfl)
  exact ⟨r21.append (r22.append r23),rfl,cursor.live,cursor.image⟩

end Discv5.NodesRecord.X86_64
