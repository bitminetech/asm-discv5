import ImportedProofs.Discv5Timers.ARM64Decisions
import Proofs.Discv5TimersARM64Segments
import Proofs.Discv5TimersARM64Calls

namespace Discv5.Timers.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

def inspectTrace (base slot now : Word) (q : Request) : List Access :=
  let first := liveSlotTrace base (slot+124) ++ vacantTrace base
  if q.marker = 0 then first else
    let second := expiryTrace base (slot+128) ++ notExpiredTrace base
    if q.deadline.toNat ≤ now.toNat then
      first ++ second ++ (seenTrace base (slot+137) ++ [mark base 22,mark base 23])
    else first ++ second

def inspectState (base now : Word) (q : Request) (s : State) :=
  let t := vacantState base q.marker (liveSlotState base q.marker s)
  if q.marker = 0 then t else
    let u := notExpiredState base q.deadline now (expiryState base q.deadline t)
    if q.deadline.toNat ≤ now.toNat then receivedState base q.received (seenState base q.received u)
    else u

theorem inspect_run {initial s : State} {slot now : Word} (q : Request)
    (entry : SaveEntry initial) (cur : Cursor initial 16 s)
    (ptr : s.readReg64 (.gpr 20) = slot) (clock : s.readReg64 (.gpr 22) = now)
    (marker : s.mem.read8 (slot+124) = q.marker)
    (deadline : q.marker ≠ 0 → s.mem.read64 (slot+128) = q.deadline)
    (answer : q.expired now → s.mem.read8 (slot+137) = q.received)
    (g0 : s.mem.canRead (slot+124) 1 = true)
    (g1 : s.mem.canRead (slot+128) 8 = true)
    (g2 : s.mem.canRead (slot+137) 1 = true) :
    let t := inspectState initial.pc now q s
    Replay initial.pc (continuation initial) s (inspectTrace initial.pc slot now q) t ∧
    Cursor initial (if q.expired now then 24 else 27) t ∧
    t.mem = s.mem ∧ (q.expired now → t.readReg64 (.gpr 2) = q.answered) := by
  obtain ⟨r0,c1⟩ := liveSlot_run entry cur (congrArg (· + 124#64) ptr) marker g0
  obtain ⟨r1,c2⟩ := vacant_run (answer := q.marker) entry c1 rfl
  rw [vacant_case] at c2
  dsimp only [inspectState,inspectTrace]
  by_cases busy : q.marker = 0
  · rw [if_pos busy] at c2
    have idle : ¬ q.expired now := fun h => h.1 busy
    rw [if_pos busy,if_pos busy,if_neg idle]
    exact ⟨r0.append r1,c2,rfl,fun h => (idle h).elim⟩
  rw [if_neg busy] at c2
  rw [if_neg busy,if_neg busy]
  obtain ⟨r2,c3⟩ := expiry_run entry c2 (congrArg (· + 128#64) ptr) (deadline busy) g1
  obtain ⟨r3,c4⟩ := notExpired_run (pos := q.deadline) entry c3 rfl clock
  rw [deadline_case] at c4
  have before := (r0.append r1).append (r2.append r3)
  by_cases due : q.deadline.toNat ≤ now.toNat
  · have active : q.expired now := ⟨busy,due⟩
    rw [if_pos due] at c4
    rw [if_pos due,if_pos due,if_pos active]
    obtain ⟨r4,c5⟩ := seen_run entry c4 (congrArg (· + 137#64) ptr) (answer active) g2
    obtain ⟨r5,c6⟩ := received_run (v := q.received) entry c5 rfl
    exact ⟨before.append (r4.append r5),c6,rfl,fun _ => answer_eq q⟩
  · have idle : ¬ q.expired now := fun h => due h.2
    rw [if_neg due] at c4
    rw [if_neg due,if_neg due,if_neg idle]
    exact ⟨before,c4,rfl,fun h => (idle h).elim⟩

end Discv5.Timers.ARM64
