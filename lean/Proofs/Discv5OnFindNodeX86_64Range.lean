import Proofs.Discv5OnFindNodeX86_64ScanBounds
namespace Discv5.OnFindNode.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def tooFarNext (pos : Address) : Site :=
  if decide (256 < pos.toNat) then 23 else 35

def tooFarState (base pos : Address) (s : Cpu) :=
  {s with flags := Flags.sub .q pos 256 s.flags, rip := sitePC base (tooFarNext pos)}

def tooFarTrace (base : Address) := [event base 33,event base 34]

theorem tooFar_run {initial s : Cpu} {pos : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 33 s) (count : s.regs.rax = pos)
    (valid : canonical (sitePC initial.rip 23) = true) :
    Replay initial.rip (continuation initial) s (tooFarTrace initial.rip) (tooFarState initial.rip pos s) ∧
      Cursor initial (tooFarNext pos) (tooFarState initial.rip pos s) := by
  let t : Cpu := {s with flags := Flags.sub .q pos 256 s.flags, rip := sitePC initial.rip 34}
  have op : instructionAt 33 = ⟨.bin .cmp .q (.reg .rax) (.imm 256),6⟩ := rfl
  have effect : step (instructionAt 33) s = t := by
    rw [op,step_cmp_reg_imm .q .rax 256 cur.live,cur.pc,site_add _ 33 34 _ rfl]
    simp [t,Cpu.getReg,Regs.get,count,Value.trunc_q]
  have obs : observe s (instructionAt 33) = event initial.rip 33 :=
    congrArg (fun p => (⟨p,6,none,none⟩ : Access)) cur.pc
  have ct : Cursor initial 34 t := ⟨rfl,cur.live,cur.image⟩
  have test : Cc.a.eval t.flags = decide (256 < pos.toNat) := by
    change (!(Flags.sub .q pos 256 s.flags).cf && !(Flags.sub .q pos 256 s.flags).zf) = _
    have zero : (Flags.sub .q pos 256 s.flags).zf = (pos == 256#64) := by
      simp only [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc_q]
      apply Bool.eq_iff_iff.mpr
      simp [beq_iff_eq, BitVec.sub_eq_iff_eq_add]
    rw [zero]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,beq_eq_false_iff_ne,
      Flags.sub,Flags.subCF,Value.uval,Value.trunc_q,decide_eq_false_iff_not]
    change (¬pos.toNat < 256) ∧ pos ≠ 256#64 ↔ 256 < pos.toNat
    rw [Ne,← BitVec.toNat_inj]
    change (¬pos.toNat < 256) ∧ ¬pos.toNat = 256 ↔ 256 < pos.toNat
    omega
  have path := ct.selectAt (yes := 23) (no := 35) entry 2 .a (-44) _ rfl test rfl rfl valid
  exact ⟨(cur.instruction entry effect obs).append path.1,path.2⟩

end Discv5.OnFindNode.X86_64
