import ImportedProofs.Discv5Timers.X86_64Decisions
import Proofs.Discv5TimersX86_64Segments
import Proofs.Discv5TimersX86_64Calls

namespace Discv5.Timers.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

structure Held (s t : Cpu) : Prop where
  memory : t.mem = s.mem
  stackEq : t.regs.rsp = s.regs.rsp
  stateEq : t.regs.rbx = s.regs.rbx
  slotEq : t.regs.rbp = s.regs.rbp
  countEq : t.regs.r12 = s.regs.r12
  nowEq : t.regs.r13 = s.regs.r13
  bestEq : t.regs.r14 = s.regs.r14
  scratchEq : t.regs.r15 = s.regs.r15

def eligibilityTrace (base slot : Word) (node : Peer) : List Access :=
  let first := forPeerTrace base slot
  if node.marker = 1 then
    let second := isPendingTrace base slot
    if node.pending = 0 then first ++ second ++ (nodeTimeTrace base (slot+128) ++ notDueTrace base)
    else first ++ second
  else first

def eligibilityState (base now : Word) (node : Peer) (s : Cpu) :=
  let t := forPeerState base node.marker s
  if node.marker = 1 then
    let u := isPendingState base node.pending t
    if node.pending = 0 then notDueState base node.check now (nodeTimeState base node.check u)
    else u
  else t

theorem eligible_run {initial s : Cpu} {slot now : Word} (node : Peer)
    (entry : SaveEntry initial) (cur : Cursor initial 32 s)
    (ptr : s.regs.rbp = slot) (clock : s.regs.r13 = now)
    (marker : s.mem.read (slot+104) = node.marker)
    (flag : node.marker = 1 → s.mem.read (slot+108) = node.pending)
    (time : node.marker = 1 → node.pending = 0 → s.mem.readSize .q (slot+128) = node.check)
    (valid : canonical (sitePC initial.rip 44) = true) :
    let t := eligibilityState initial.rip now node s
    Replay initial.rip (continuation initial) s (eligibilityTrace initial.rip slot node) t ∧
    Cursor initial (if node.due now then 39 else 44) t ∧
    Held s t ∧ (node.due now → t.regs.rax = node.check) := by
  obtain ⟨first,c1⟩ := forPeer_run entry cur ptr marker valid
  rw [member_case] at c1
  dsimp only [eligibilityState,eligibilityTrace]
  by_cases live : node.marker = 1
  case neg =>
    have bad : ¬ node.due now := fun h => live h.1
    rw [if_neg live] at c1
    rw [if_neg live,if_neg live,if_neg bad]
    exact ⟨first,c1,by constructor <;> rfl,fun h => (bad h).elim⟩
  rw [if_pos live] at c1
  rw [if_pos live,if_pos live]
  obtain ⟨r3,c3⟩ := isPending_run entry c1 ptr (flag live) valid
  have both := first.append r3
  rw [pending_case] at c3
  by_cases idle : node.pending = 0
  case neg =>
    have bad : ¬ node.due now := fun h => idle h.2.1
    rw [if_neg idle] at c3
    rw [if_neg idle,if_neg idle,if_neg bad]
    exact ⟨both,c3,by constructor <;> rfl,fun h => (bad h).elim⟩
  rw [if_pos idle] at c3
  rw [if_pos idle,if_pos idle]
  obtain ⟨r4,c4⟩ := nodeTime_run entry c3 (congrArg (· + 128#64) ptr) (time live idle)
  obtain ⟨r5,c5⟩ := notDue_run (pos := node.check) entry c4 rfl clock valid
  rw [due_case] at c5
  have due : node.due now ↔ node.check.toNat ≤ now.toNat :=
    ⟨fun h => h.2.2,fun h => ⟨live,idle,h⟩⟩
  simp only [due]
  exact ⟨both.append (r4.append r5),c5,by constructor <;> rfl,fun _ => rfl⟩

end Discv5.Timers.X86_64
