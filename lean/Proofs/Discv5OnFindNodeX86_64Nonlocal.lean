import Proofs.Discv5OnFindNodeX86_64Kind

namespace Discv5.OnFindNode.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def remoteNodeTarget (answer : Address) : Site := if !(answer == 0#64) then 61 else 58
def remoteNodeTrace (base : Address) := [event base 56,event base 57]
def remoteNodeState (base answer : Address) (s : Cpu) :=
  testRax s (sitePC base (remoteNodeTarget answer))

theorem remoteNode_run {initial s : Cpu} {answer : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 56 s) (arg : s.regs.rax = answer)
    (valid : canonical (sitePC initial.rip 61) = true) :
    Replay initial.rip (continuation initial) s (remoteNodeTrace initial.rip) (remoteNodeState initial.rip answer s) ∧
      Cursor initial (remoteNodeTarget answer) (remoteNodeState initial.rip answer s) := by
  obtain ⟨a,ct,z⟩ := cur.testAt (j := 57) entry rfl rfl
  rw [arg] at z
  have path := ct.selectAt (yes := 61) (no := 58) entry 2 .ne 17 (!(answer == 0#64)) rfl (congrArg Bool.not z) rfl rfl valid
  exact ⟨a.append path.1,path.2⟩

end Discv5.OnFindNode.X86_64
