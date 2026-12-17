import ImportedProofs.Discv5Timers.X86_64Decisions
import Proofs.Discv5TimersX86_64Segments
import Proofs.Discv5TimersX86_64Calls

namespace Discv5.Timers.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

def inspectTrace (base slot now : Word) (q : Request) : List Access :=
  let first := vacantTrace base slot
  if q.marker = 0 then first else
    let second := notExpiredTrace base slot
    if q.deadline.toNat ≤ now.toNat then
      first ++ second ++ (clearOkTrace base ++ [readEvent base 17 (slot+137) 1,event base 18])
    else first ++ second

def inspectState (base now : Word) (q : Request) (s : Cpu) :=
  let t := vacantState base q.marker s
  if q.marker = 0 then t else
    let u := notExpiredState base now q.deadline t
    if q.deadline.toNat ≤ now.toNat then receivedState base q.received (clearOkState base u)
    else u

theorem inspect_run {initial s : Cpu} {slot now : Word} (q : Request)
    (entry : SaveEntry initial) (cur : Cursor initial 12 s)
    (ptr : s.regs.rbp = slot) (clock : s.regs.r13 = now)
    (marker : s.mem.read (slot+124) = q.marker)
    (deadline : q.marker ≠ 0 → s.mem.readSize .q (slot+128) = q.deadline)
    (answer : q.expired now → s.mem.read (slot+137) = q.received)
    (valid : canonical (sitePC initial.rip 22) = true) :
    let t := inspectState initial.rip now q s
    Replay initial.rip (continuation initial) s (inspectTrace initial.rip slot now q) t ∧
    Cursor initial (if q.expired now then 19 else 22) t ∧
    t.mem = s.mem ∧ (q.expired now → t.regs.rdx = q.answered) := by
  obtain ⟨r0,c1⟩ := vacant_run entry cur ptr marker valid
  rw [vacant_case] at c1
  dsimp only [inspectState,inspectTrace]
  by_cases busy : q.marker = 0
  · rw [if_pos busy] at c1
    have idle : ¬ q.expired now := fun h => h.1 busy
    rw [if_pos busy,if_pos busy,if_neg idle]
    exact ⟨r0,c1,rfl,fun h => (idle h).elim⟩
  rw [if_neg busy] at c1
  rw [if_neg busy,if_neg busy]
  obtain ⟨r1,c2⟩ := notExpired_run entry c1 clock ptr (deadline busy) valid
  rw [deadline_case] at c2
  by_cases due : q.deadline.toNat ≤ now.toNat
  · have active : q.expired now := ⟨busy,due⟩
    rw [if_pos due] at c2
    rw [if_pos due,if_pos due,if_pos active]
    obtain ⟨r2,c3⟩ := clearOk_run entry c2
    obtain ⟨r3,c4⟩ := received_run entry c3 ptr (answer active) rfl
    exact ⟨(r0.append r1).append (r2.append r3),c4,rfl,fun _ => answer_eq q⟩
  · have idle : ¬ q.expired now := fun h => due h.2
    rw [if_neg due] at c2
    rw [if_neg due,if_neg due,if_neg idle]
    exact ⟨r0.append r1,c2,rfl,fun h => (idle h).elim⟩

end Discv5.Timers.X86_64
