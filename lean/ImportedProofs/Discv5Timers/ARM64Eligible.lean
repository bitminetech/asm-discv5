import ImportedProofs.Discv5Timers.ARM64Decisions
import Proofs.Discv5TimersARM64Segments
import Proofs.Discv5TimersARM64Calls

namespace Discv5.Timers.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

structure Held (s t : State) : Prop where
  memory : t.mem = s.mem
  stackEq : t.sp = s.sp
  stateEq : t.readReg64 (.gpr 19) = s.readReg64 (.gpr 19)
  slotEq : t.readReg64 (.gpr 20) = s.readReg64 (.gpr 20)
  countEq : t.readReg64 (.gpr 21) = s.readReg64 (.gpr 21)
  nowEq : t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22)
  bestEq : t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23)
  scratchEq : t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28)

def eligibilityTrace (base slot : Word) (node : Peer) : List Access :=
  let first := presenceTrace base (slot+104) ++ forPeerTrace base
  if node.marker = 1 then
    let second := pendingTrace base (slot+108) ++ isPendingTrace base
    if node.pending = 0 then first ++ second ++ (nodeTimeTrace base (slot+128) ++ notDueTrace base)
    else first ++ second
  else first

def eligibilityState (base now : Word) (node : Peer) (s : State) :=
  let t := forPeerState base node.marker (presenceState base node.marker s)
  if node.marker = 1 then
    let u := isPendingState base node.pending (pendingState base node.pending t)
    if node.pending = 0 then notDueState base node.check now (nodeTimeState base node.check u)
    else u
  else t

theorem eligible_run {initial s : State} {slot now : Word} (node : Peer)
    (entry : SaveEntry initial) (cur : Cursor initial 38 s)
    (ptr : s.readReg64 (.gpr 20) = slot) (clock : s.readReg64 (.gpr 22) = now)
    (marker : s.mem.read8 (slot+104) = node.marker)
    (flag : node.marker = 1 → s.mem.read8 (slot+108) = node.pending)
    (time : node.marker = 1 → node.pending = 0 → s.mem.read64 (slot+128) = node.check)
    (g0 : s.mem.canRead (slot+104) 1 = true)
    (g1 : s.mem.canRead (slot+108) 1 = true)
    (g2 : s.mem.canRead (slot+128) 8 = true) :
    let t := eligibilityState initial.pc now node s
    Replay initial.pc (continuation initial) s (eligibilityTrace initial.pc slot node) t ∧
    Cursor initial (if node.due now then 46 else 51) t ∧
    Held s t ∧ (node.due now → t.readReg64 (.gpr 9) = node.check) := by
  obtain ⟨r0,c0⟩ := presence_run entry cur (congrArg (· + 104#64) ptr) marker g0
  obtain ⟨r1,c1⟩ := forPeer_run (v := node.marker) entry c0 rfl
  have first := r0.append r1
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
  obtain ⟨r2,c2⟩ := pending_run entry c1 (congrArg (· + 108#64) ptr) (flag live) g1
  obtain ⟨r3,c3⟩ := isPending_run (answer := node.pending) entry c2 rfl
  have both := first.append (r2.append r3)
  rw [pending_case] at c3
  by_cases idle : node.pending = 0
  case neg =>
    have bad : ¬ node.due now := fun h => idle h.2.1
    rw [if_neg idle] at c3
    rw [if_neg idle,if_neg idle,if_neg bad]
    exact ⟨both,c3,by constructor <;> rfl,fun h => (bad h).elim⟩
  rw [if_pos idle] at c3
  rw [if_pos idle,if_pos idle]
  obtain ⟨r4,c4⟩ := nodeTime_run entry c3 (congrArg (· + 128#64) ptr) (time live idle) g2
  obtain ⟨r5,c5⟩ := notDue_run (pos := node.check) entry c4 rfl clock
  rw [due_case] at c5
  have due : node.due now ↔ node.check.toNat ≤ now.toNat :=
    ⟨fun h => h.2.2,fun h => ⟨live,idle,h⟩⟩
  simp only [due]
  exact ⟨both.append (r4.append r5),c5,by constructor <;> rfl,fun _ => rfl⟩

end Discv5.Timers.ARM64
