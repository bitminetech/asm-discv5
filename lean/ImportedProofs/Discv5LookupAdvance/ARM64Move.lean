import ImportedProofs.Discv5LookupAdvance.ARM64Walk
namespace Discv5.LookupAdvance.ARM64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.ARM64
open SendMessage (Layout)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

structure Steady (s t : State) : Prop extends Travel s t where
  pos : t.readReg64 (.gpr 21) = s.readReg64 (.gpr 21)
  total : t.readReg64 (.gpr 20) = s.readReg64 (.gpr 20)
  held : t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23)

theorem Steady.search {q u : Address} {pos : Nat} (step : Steady s t)
    (h : Searching l i code initial pos progress q s) (atPC : t.pc = u) :
    Searching l i code initial pos progress u t :=
  ⟨step.pins h.toIndexed atPC,step.pos.trans h.posReg,step.total.trans h.totalReg,
    step.held.trans h.heldReg⟩

theorem travel_countState (s : State) (base pos bound : Address) :
    Steady s (countState base pos bound s) := by
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

theorem travel_askState (s : State) (base pos bound : Address) :
    Steady s (askState base pos bound s) := by
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

theorem travel_probe (s : State) (base q pos : Address) :
    Steady s (probe base q pos s) := by
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

theorem travel_seek (s : State) (base q pos : Address) :
    Steady s (seek base q pos s) := by
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

theorem travel_nonzeroState (s : State) (base flag : Address) :
    Steady s (nonzeroState base flag s) := by
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

theorem travel_limitState (s : State) (base pos : Address) :
    Steady s (limitState base pos s) := by
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

theorem travel_countStep (s : State) (base : Address) :
    Travel s (countStep base s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem travel_askStep (s : State) (base : Address) :
    Travel s (askStep base s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem travel_resetPass (s : State) (base : Address) :
    Travel s (resetPass base s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem travel_delayed (s : State) (base : Address) :
    Travel s (delayed base s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem travel_launched (s : State) (base : Address) :
    Travel s (launched base s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem travel_outstandingState (s : State) (base active held : Address) :
    Travel s (outstandingState base active held s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem travel_pendingState (s : State) (base flag : Address) :
    Travel s (pendingState base flag s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Discv5.LookupAdvance.ARM64
