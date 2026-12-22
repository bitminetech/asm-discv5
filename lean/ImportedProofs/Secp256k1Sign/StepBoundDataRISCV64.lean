import ImportedProofs.Secp256k1Sign.StepCycleDataRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Discv5.LogDistance.RISCV64 (Site)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

variable {K L : Word → Prop} {x v : CPU} {tr : Report}

theorem SeedLog.active {clock seed} (log : SeedLog L K l base t i x clock seed)
    (ok : i.check = .ready es) : seed.isSome ∧ clock = (clockOps t) := by
  cases log with
  | reject failed => rw [ok] at failed; exact (failed rfl).elim
  | send => exact ⟨rfl,rfl⟩

theorem SeedLog.inactive {clock seed} (log : SeedLog L K l base t i x clock seed)
    (bad : i.check.status ≠ 0) : seed = none := by
  cases log with
  | reject => rfl
  | send ok => rw [ok] at bad; exact (bad rfl).elim

def CommitData (L K : Word → Prop) (l : LinkLayout) (base : Word)
    (t x : CPU) (i : Input) (es : List Event) (log : LocalTrace) :=
  ∃ a y z q w, x = success z ∧ Committed L K l base t a y z i es ∧
    Seeded L l base t (clockEnd t) q i es ∧ LaidOut K l base t q a i es ∧
    cursorData log.report.step.clock t ++ [[]] ++
      cursorData (queueCode.map ordinary) q = log.setup ∧
    CycleData l base (a.reg 9) (a.reg 20) (a.reg 21) a
      (es.map (dispatch i.node i.events)) y log.loop ∧
    TimerStage l base (a.reg 9) (a.reg 21) i es y w ∧
    WakeStage l base (a.reg 9) (a.reg 21) i w z ∧
    (cursorData (tailMove.map ordinary) y ++ [[]]) ++
      (cursorData (tailMove.map ordinary) w ++ [[]]) ++ cursorData (successOps.map ordinary) z = log.finish

structure BoundData (L K : Word → Prop) (l : LinkLayout) (base : Word)
    (s t x : CPU) (i : Input) (tr : Report) : Prop where
  opening : openingData s i = openingRows (s.reg 2) (s.reg 13) (s.reg 12) i.scratch
  validation : 65536 ≤ i.scratch →
    ∃ u, Advances l base i.events (scanning s) 0 i.count u tr.step.checks
        (boundaryRows s x i tr).advances ∧
      Run l base u tr.budget t ∧
      cursorData tr.budget u = (boundaryRows s x i tr).budget
  stop : i.check.status ≠ 0 →
    (localTrace s x i tr).setup = [] ∧ (localTrace s x i tr).loop = [] ∧ (localTrace s x i tr).finish = []
  commit : ∀ es, i.check = .ready es → CommitData L K l base t x i es (localTrace s x i tr)
  restore : cursorData (leaveOps.map ordinary) x = restoreRows (s.reg 2 - 112)

theorem Observed.data (one : Observed P L K l base s t x v i tr)
    (a : Permit P L K l base s i) : BoundData L K l base s t x i tr := by
  have h := one.record.run
  refine ⟨a.opening,one.advance_data a,?_,?_,h.restore a⟩
  · intro bad
    have empty : iterations base t i = [] := by
      unfold iterations
      split
      next ok => rw [ok] at bad; exact (bad rfl).elim
      all_goals rfl
    simp [localTrace,one.record.reseed.inactive bad,one.schedule,empty]
  · intro es ok
    obtain ⟨active,clock⟩ := one.record.reseed.active ok
    have start := h.survey
    have body := h.body
    cases body with
    | reject failed => rw [ok] at failed; exact (failed rfl).elim
    | @commit items d y z ready c =>
      rw [ok] at ready
      cases ready
      obtain ⟨w,timer,wake,finish⟩ := c.tail_rows start
      have trace := c.events.tour.data
      have last := c.start.finish_pointer
      obtain ⟨q,seed,placed⟩ := c.start
      refine ⟨d,y,z,q,w,rfl,c,seed,placed,?_,?_,timer,wake,?_⟩
      · simp only [localTrace,active,if_true,clock]
        exact seed.setup_data start a ok
      · rw [placed.stack,placed.scratch,last] at trace
        simp only [localTrace,one.schedule,iterations,ok,placed.scratch]
        exact trace
      · simpa only [localTrace,active,if_true] using finish

end Discv5.Step.RISCV64
