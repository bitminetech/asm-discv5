import Proofs.Discv5LookupStartX86_64Gates

namespace Discv5.LookupStart.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def activeNext (flag : Address) : Site := if flag == 0#64 then 22 else 14

open Discv5.ChallengeFind.X86_64 (relative)

def activeTrace (base q : Address) :=
  [readEvent base 12 (q+32) 8,event base 13]

def activeState (base flag : Address) (s : Cpu) :=
  {s with flags := Flags.sub .q flag 0 s.flags, rip := sitePC base (activeNext flag)}

theorem active_run {initial s : Cpu} {q flag : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 12 s) (arg : s.regs.rbp = q) (word : s.mem.readSize .q (q+32) = flag)
    (valid : canonical (sitePC initial.rip 22) = true) :
    Replay initial.rip (continuation initial) s (activeTrace initial.rip q) (activeState initial.rip flag s) ∧
      Cursor initial (activeNext flag) (activeState initial.rip flag s) := by
  let t : Cpu := {s with flags := Flags.sub .q flag 0 s.flags, rip := sitePC initial.rip 13}
  have op : instructionAt 12 = ⟨.bin .cmp .q (.mem (relative .rbp 32)) (.imm 0),5⟩ := rfl
  have addr : s.regs.get .rbp = q := arg
  have effect : step (instructionAt 12) s = t := by
    rw [op,step_cmp_mem_imm .q _ 0 cur.live rfl,relative_addr,addr,word,cur.pc,site_add _ 12 13 _ rfl]
    rfl
  have obs : observe s (instructionAt 12) = readEvent initial.rip 12 (q+32) 8 := by
    unfold readEvent
    rw [op]
    simp only [observe,Discv5.NodeAdd.X86_64.observe,relative_addr,addr,cur.pc,Size.bytes]
  have ct : Cursor initial 13 t := ⟨rfl,cur.live,cur.image⟩
  have z : t.flags.zf = (flag == 0#64) := by simp [t,Flags.sub,Flags.subResult,Flags.fromResult,Value.isZero]
  have after := ct.selectAt (yes := 22) (no := 14) entry 2 .e 27 (flag == 0#64) rfl z rfl rfl valid
  exact ⟨(cur.instruction entry effect obs).append after.1,after.2⟩

end Discv5.LookupStart.X86_64
