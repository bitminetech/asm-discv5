import Proofs.Discv5RequestEndX86_64Timestamp

namespace Discv5.RequestEnd.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def thresholdJump (v : BitVec 8) := decide (v.toNat + 1 < 3)
def thresholdTarget (v : BitVec 8) : Site := if thresholdJump v then 60 else 35
def thresholdTrace (base : Address) : List Access := [event base 33,event base 34]

def thresholdFlags (v : BitVec 8) (s : Cpu) :=
  Flags.sub .d (Value.trunc .d (raised v)) (Value.trunc .d 3) s.flags

private theorem thresholdTest : ∀ v : BitVec 8,
    Flags.subCF .d (Value.trunc .d (raised v)) (Value.trunc .d 3) = thresholdJump v := by
  decide +kernel

def thresholdState (base : Address) (v : BitVec 8) (s : Cpu) :=
  {s with flags := thresholdFlags v s, rip := sitePC base (thresholdTarget v)}

theorem threshold_run {initial s : Cpu} {v : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 33 s) (arg : s.regs.rax = raised v)
    (valid : canonical (sitePC initial.rip 60) = true) :
    Replay initial.rip (continuation initial) s (thresholdTrace initial.rip) (thresholdState initial.rip v s) ∧
      Cursor initial (thresholdTarget v) (thresholdState initial.rip v s) := by
  let u : Cpu := {s with flags := thresholdFlags v s, rip := sitePC initial.rip 34}
  have op : instructionAt 33 = ⟨.bin .cmp .d (.reg .rax) (.imm 3),3⟩ := rfl
  have cmp : step (instructionAt 33) s = u := by
    rw [op,step_cmp_reg_imm .d .rax 3 cur.live,cur.pc,site_add _ 33 34 _ rfl]
    simp [Cpu.getReg,Regs.get,arg,u,thresholdFlags]
  have obs : observe s (instructionAt 33) = event initial.rip 33 := by
    unfold event
    rw [op]
    exact congrArg (fun p => (⟨p,3,none,none⟩ : Access)) cur.pc
  have ct : Cursor initial 34 u := ⟨rfl,cur.live,cur.image⟩
  have pick : Cc.b.eval u.flags = thresholdJump v := thresholdTest v
  have path := ct.selectAt (yes := 60) (no := 35) entry 2 .b 97 (thresholdJump v) rfl pick rfl rfl valid
  exact ⟨(cur.instruction entry cmp obs).append path.1,path.2⟩

end Discv5.RequestEnd.X86_64
