import Proofs.Discv5OnNodesX86_64FrameSteps
namespace Discv5.OnNodes.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

theorem sub_zf (a b : Address) (flags : Flags) : (Flags.sub .q a b flags).zf = (a == b) := by
  change (Value.trunc .q (Value.trunc .q (a - b)) == 0#64) = (a == b)
  simp only [Value.trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h
    exact (by simpa [h] using (BitVec.sub_add_cancel a b).symm)
  · intro h
    rw [h,BitVec.sub_self]

open Discv5.ChallengeFind.X86_64 (relative)

def idSizeNext (flag : Address) : Site := if !(flag == 8#64) then 95 else 10

def idSizeTrace (base q : Address) :=
  [readEvent base 8 (q+72) 8,event base 9]

def idSizeState (base flag : Address) (s : Cpu) :=
  {s with flags := Flags.sub .q flag 8 s.flags, rip := sitePC base (idSizeNext flag)}

theorem idSize_run {initial s : Cpu} {q flag : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 8 s) (arg : s.regs.r15 = q) (word : s.mem.readSize .q (q+72) = flag)
    (valid : canonical (sitePC initial.rip 95) = true) :
    Replay initial.rip (continuation initial) s (idSizeTrace initial.rip q) (idSizeState initial.rip flag s) ∧
      Cursor initial (idSizeNext flag) (idSizeState initial.rip flag s) := by
  let t : Cpu := {s with flags := Flags.sub .q flag 8 s.flags, rip := sitePC initial.rip 9}
  have op : instructionAt 8 = ⟨.bin .cmp .q (.mem (relative .r15 72)) (.imm 8),5⟩ := rfl
  have addr : s.regs.get .r15 = q := arg
  have effect : step (instructionAt 8) s = t := by
    rw [op,step_cmp_mem_imm .q _ 8 cur.live rfl,relative_addr,addr,word,cur.pc,site_add _ 8 9 _ rfl]
    rfl
  have obs : observe s (instructionAt 8) = readEvent initial.rip 8 (q+72) 8 := by
    unfold readEvent
    rw [op]
    simp only [observe,Discv5.NodeAdd.X86_64.observe,relative_addr,addr,cur.pc,Size.bytes]
  have ct : Cursor initial 9 t := ⟨rfl,cur.live,cur.image⟩
  have z : Cc.ne.eval t.flags = (!(flag == 8#64)) := congrArg Bool.not (sub_zf flag 8 s.flags)
  have after := ct.selectAt (yes := 95) (no := 10) entry 6 .ne 345 (!(flag == 8#64)) rfl z rfl rfl valid
  exact ⟨(cur.instruction entry effect obs).append after.1,after.2⟩


def kindNext (flag : Address) : Site := if !(flag == 2#64) then 95 else 25

def kindTrace (base q : Address) :=
  [readEvent base 23 (q+0) 8,event base 24]

def kindState (base flag : Address) (s : Cpu) :=
  {s with flags := Flags.sub .q flag 2 s.flags, rip := sitePC base (kindNext flag)}

theorem kind_run {initial s : Cpu} {q flag : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 23 s) (arg : s.regs.rax = q) (word : s.mem.readSize .q (q+0) = flag)
    (valid : canonical (sitePC initial.rip 95) = true) :
    Replay initial.rip (continuation initial) s (kindTrace initial.rip q) (kindState initial.rip flag s) ∧
      Cursor initial (kindNext flag) (kindState initial.rip flag s) := by
  let t : Cpu := {s with flags := Flags.sub .q flag 2 s.flags, rip := sitePC initial.rip 24}
  have op : instructionAt 23 = ⟨.bin .cmp .q (.mem (relative .rax 0)) (.imm 2),4⟩ := rfl
  have addr : s.regs.get .rax = q := arg
  have effect : step (instructionAt 23) s = t := by
    rw [op,step_cmp_mem_imm .q _ 2 cur.live rfl,relative_addr,addr,word,cur.pc,site_add _ 23 24 _ rfl]
    rfl
  have obs : observe s (instructionAt 23) = readEvent initial.rip 23 (q+0) 8 := by
    unfold readEvent
    rw [op]
    simp only [observe,Discv5.NodeAdd.X86_64.observe,relative_addr,addr,cur.pc,Size.bytes]
  have ct : Cursor initial 24 t := ⟨rfl,cur.live,cur.image⟩
  have z : Cc.ne.eval t.flags = (!(flag == 2#64)) := congrArg Bool.not (sub_zf flag 2 s.flags)
  have after := ct.selectAt (yes := 95) (no := 25) entry 6 .ne 279 (!(flag == 2#64)) rfl z rfl rfl valid
  exact ⟨(cur.instruction entry effect obs).append after.1,after.2⟩


end Discv5.OnNodes.X86_64
