import Proofs.Discv5LookupAdvanceX86_64Cycle

namespace Discv5.LookupAdvance.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000


def limitNext (pos : Address) : Site :=
  if decide (3 ≤ pos.toNat) then 56 else 40

def limitState (base pos : Address) (s : Cpu) :=
  {s with flags := Flags.sub .q pos 3 s.flags, rip := sitePC base (limitNext pos)}

def limitTrace (base : Address) := [event base 38,event base 39]

theorem limit_run {initial s : Cpu} {pos : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 38 s) (count : s.regs.rbp = pos)
    (valid : canonical (sitePC initial.rip 56) = true) :
    Replay initial.rip (continuation initial) s (limitTrace initial.rip) (limitState initial.rip pos s) ∧
      Cursor initial (limitNext pos) (limitState initial.rip pos s) := by
  let t : Cpu := {s with flags := Flags.sub .q pos 3 s.flags, rip := sitePC initial.rip 39}
  have op : instructionAt 38 = ⟨.bin .cmp .q (.reg .rbp) (.imm 3),4⟩ := rfl
  have effect : step (instructionAt 38) s = t := by
    rw [op,step_cmp_reg_imm .q .rbp 3 cur.live,cur.pc,site_add _ 38 39 _ rfl]
    simp [t,Cpu.getReg,Regs.get,count,Value.trunc_q]
  have obs : observe s (instructionAt 38) = event initial.rip 38 :=
    congrArg (fun p => (⟨p,4,none,none⟩ : Access)) cur.pc
  have ct : Cursor initial 39 t := ⟨rfl,cur.live,cur.image⟩
  have test : Cc.ae.eval t.flags = decide (3 ≤ pos.toNat) := by
    change (!(Flags.sub .q pos 3 s.flags).cf) = _
    simp [Flags.sub,Flags.subCF,Value.uval,Value.trunc_q]
    by_cases h : pos.toNat < 3
    · simp [h,Nat.not_le_of_gt h]
    · simp [h,Nat.le_of_not_gt h]
  have path := ct.selectAt (yes := 56) (no := 40) entry 2 .ae 61 _ rfl test rfl rfl valid
  exact ⟨(cur.instruction entry effect obs).append path.1,path.2⟩

end Discv5.LookupAdvance.X86_64
