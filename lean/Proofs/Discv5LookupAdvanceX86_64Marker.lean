import Proofs.Discv5LookupAdvanceX86_64Locate

namespace Discv5.LookupAdvance.X86_64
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

def pendingNext (flag : Address) : Site := if !(flag == 1#64) then 28 else 27

def pendingTrace (base q : Address) :=
  [readEvent base 25 (q+104) 8,event base 26]

def pendingState (base flag : Address) (s : Cpu) :=
  {s with flags := Flags.sub .q flag 1 s.flags, rip := sitePC base (pendingNext flag)}

theorem pending_run {initial s : Cpu} {q flag : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 25 s) (arg : s.regs.r13 = q) (word : s.mem.readSize .q (q+104) = flag)
    (valid : canonical (sitePC initial.rip 28) = true) :
    Replay initial.rip (continuation initial) s (pendingTrace initial.rip q) (pendingState initial.rip flag s) ∧
      Cursor initial (pendingNext flag) (pendingState initial.rip flag s) := by
  let t : Cpu := {s with flags := Flags.sub .q flag 1 s.flags, rip := sitePC initial.rip 26}
  have op : instructionAt 25 = ⟨.bin .cmp .q (.mem (relative .r13 104)) (.imm 1),5⟩ := rfl
  have addr : s.regs.get .r13 = q := arg
  have effect : step (instructionAt 25) s = t := by
    rw [op,step_cmp_mem_imm .q _ 1 cur.live rfl,relative_addr,addr,word,cur.pc,site_add _ 25 26 _ rfl]
    rfl
  have obs : observe s (instructionAt 25) = readEvent initial.rip 25 (q+104) 8 := by
    unfold readEvent
    rw [op]
    simp only [observe,Discv5.NodeAdd.X86_64.observe,relative_addr,addr,cur.pc,Size.bytes]
  have ct : Cursor initial 26 t := ⟨rfl,cur.live,cur.image⟩
  have z : Cc.ne.eval t.flags = (!(flag == 1#64)) := congrArg Bool.not (sub_zf flag 1 s.flags)
  have after := ct.selectAt (yes := 28) (no := 27) entry 2 .ne 3 (!(flag == 1#64)) rfl z rfl rfl valid
  exact ⟨(cur.instruction entry effect obs).append after.1,after.2⟩

def nonzeroNext (flag : Address) : Site := if !(flag == 0#64) then 57 else 38

def nonzeroTrace (base q : Address) :=
  [readEvent base 36 (q+104) 8,event base 37]

def nonzeroState (base flag : Address) (s : Cpu) :=
  {s with flags := Flags.sub .q flag 0 s.flags, rip := sitePC base (nonzeroNext flag)}

theorem nonzero_run {initial s : Cpu} {q flag : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 36 s) (arg : s.regs.r13 = q) (word : s.mem.readSize .q (q+104) = flag)
    (valid : canonical (sitePC initial.rip 57) = true) :
    Replay initial.rip (continuation initial) s (nonzeroTrace initial.rip q) (nonzeroState initial.rip flag s) ∧
      Cursor initial (nonzeroNext flag) (nonzeroState initial.rip flag s) := by
  let t : Cpu := {s with flags := Flags.sub .q flag 0 s.flags, rip := sitePC initial.rip 37}
  have op : instructionAt 36 = ⟨.bin .cmp .q (.mem (relative .r13 104)) (.imm 0),5⟩ := rfl
  have addr : s.regs.get .r13 = q := arg
  have effect : step (instructionAt 36) s = t := by
    rw [op,step_cmp_mem_imm .q _ 0 cur.live rfl,relative_addr,addr,word,cur.pc,site_add _ 36 37 _ rfl]
    rfl
  have obs : observe s (instructionAt 36) = readEvent initial.rip 36 (q+104) 8 := by
    unfold readEvent
    rw [op]
    simp only [observe,Discv5.NodeAdd.X86_64.observe,relative_addr,addr,cur.pc,Size.bytes]
  have ct : Cursor initial 37 t := ⟨rfl,cur.live,cur.image⟩
  have z : Cc.ne.eval t.flags = (!(flag == 0#64)) := congrArg Bool.not (sub_zf flag 0 s.flags)
  have after := ct.selectAt (yes := 57) (no := 38) entry 2 .ne 70 (!(flag == 0#64)) rfl z rfl rfl valid
  exact ⟨(cur.instruction entry effect obs).append after.1,after.2⟩

end Discv5.LookupAdvance.X86_64
