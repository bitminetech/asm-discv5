import Proofs.Discv5NodesRecordX86_64Skip
import Proofs.Discv5NodesRecordX86_64Width
import X86.Theorems

namespace Discv5.NodesRecord.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

def lengthTarget (n : Address) : Site := if 55 < n.toNat then 17 else 21

def lengthTrace (base item : Address) : List Access :=
  [⟨sitePC base 13,4,some (item+16#64,8),none⟩,event base 14,event base 15,event base 16]

def tested (s : Cpu) (base n : Address) : Cpu :=
  {s with
    regs := {s.regs with rcx := n,r14 := 1},
    flags := Flags.sub .q n 55 s.flags, rip := sitePC base (lengthTarget n)}

theorem length_run {initial s : Cpu} (entry : SaveEntry initial)
    (cursor : Cursor initial 13 s) {item n : Address}
    (arg : s.regs.rbx = item) (data : s.mem.readSize .q (item+16#64) = n)
    (canonicalShort : canonical (sitePC initial.rip 21) = true) :
    Replay initial.rip (continuation initial) s (lengthTrace initial.rip item) (tested s initial.rip n) ∧
    Cursor initial (lengthTarget n) (tested s initial.rip n) := by
  let a := movePC s .rcx n (sitePC initial.rip 14)
  let b := movePC a .r14 1 (sitePC initial.rip 15)
  let c := {b with flags := Flags.sub .q n 55 s.flags, rip := sitePC initial.rip 16}
  let ea : Ea := {base := some .rbx, disp := 16}
  have addr : ea.addr s (s.rip + BitVec.ofNat 64 4) = item + 16#64 := by
    simp [ea,Ea.addr,Ea.offset,Regs.get,arg]
  have load := cursor.loadAt (j := 14) entry .rcx ea 4 rfl rfl (by decide)
  dsimp only at load
  rw [addr,data] at load
  obtain ⟨r13,ca⟩ := load
  change Cursor initial 14 a at ca
  have set : step (instructionAt 14) a = b := by
    change step ⟨.mov .d (.reg .r14) (.imm 1),6⟩ a = _
    rw [step_mov_reg_imm .d .r14 1 ca.live, ca.pc, site_add _ 14 15 _ (by decide)]
    rfl
  have r14 := ca.instruction entry set (show observe a (instructionAt 14) = event initial.rip 14 from rfl)
  have cb : Cursor initial 15 b := ⟨rfl,cursor.live,cursor.image⟩
  have cmp : step (instructionAt 15) b = c := by
    change step ⟨.bin .cmp .q (.reg .rcx) (.imm 55),4⟩ b =
      {b with rip := sitePC initial.rip 16, flags := Flags.sub .q (b.regs.get .rcx) 55 b.flags}
    rw [step_cmp_reg_imm .q .rcx 55 cb.live,cb.pc,site_add _ 15 16 _ (by decide)]
    have mask (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
    simp [Cpu.getReg,Value.trunc,Size.mask,mask]
  have r15 := cb.instruction entry cmp (show observe b (instructionAt 15) = event initial.rip 15 from rfl)
  have cc : Cursor initial 16 c := ⟨rfl,cursor.live,cursor.image⟩
  have test : Cc.be.eval c.flags = !decide (55 < n.toNat) := by
    rw [← show Cc.a.eval c.flags = decide (55 < n.toNat) from ChallengeFind.X86_64.above n 55 s.flags]
    change (c.flags.cf || c.flags.zf) = !(!c.flags.cf && !c.flags.zf)
    cases c.flags.cf <;> cases c.flags.zf <;> rfl
  have branch : step (instructionAt 16) c = tested s initial.rip n := by
    have ok (_ : Cc.be.eval c.flags = true) : canonical (c.rip + BitVec.ofNat 64 2 + 15) = true := by
      rw [cc.pc,BitVec.add_assoc,site_add _ 16 21 _ (by decide)]
      exact canonicalShort
    change step ⟨.jcc .be 15,2⟩ c = c.setRip (sitePC initial.rip (lengthTarget n))
    rw [step_jcc .be 15 cc.live ok,test]
    by_cases high : 55 < n.toNat
    · rw [if_neg (by simp [high]),lengthTarget,if_pos high,cc.pc,site_add _ 16 17 _ (by decide)]
      rfl
    · rw [if_pos (by simp [high]),lengthTarget,if_neg high,cc.pc,BitVec.add_assoc,site_add _ 16 21 _ (by decide)]
      rfl
  have r16 := cc.instruction entry branch (show observe c (instructionAt 16) = event initial.rip 16 from rfl)
  exact ⟨r13.append (r14.append (r15.append r16)),rfl,cursor.live,cursor.image⟩

end Discv5.NodesRecord.X86_64
