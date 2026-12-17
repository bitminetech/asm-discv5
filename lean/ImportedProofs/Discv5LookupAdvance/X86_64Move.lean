import ImportedProofs.Discv5LookupAdvance.X86_64Walk
namespace Discv5.LookupAdvance.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

structure Steady (s t : Cpu) : Prop extends Travel s t where
  pos : t.regs.r12 = s.regs.r12
  total : t.regs.rbp = s.regs.rbp
  held : t.regs.r14 = s.regs.r14

theorem Steady.search {q u : Address} {pos : Nat} (step : Steady s t)
    (h : Searching l i code initial pos progress q s) (atPC : t.rip = u) :
    Searching l i code initial pos progress u t :=
  ⟨step.pins h.toIndexed atPC,step.pos.trans h.posReg,step.total.trans h.totalReg,
    step.held.trans h.heldReg⟩

theorem travel_countState (s : Cpu) (base pos bound : Address) :
    Steady s (countState base pos bound s) := by
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

theorem travel_askState (s : Cpu) (base pos bound : Address) :
    Steady s (askState base pos bound s) := by
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

theorem travel_probe (s : Cpu) (base q : Address) (j : Fin 16) :
    Steady s (probe base q j s) := by
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

theorem travel_seek (s : Cpu) (base q : Address) (j : Fin 16) :
    Steady s (seek base q j s) := by
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

theorem travel_nonzeroState (s : Cpu) (base flag : Address) :
    Steady s (nonzeroState base flag s) := by
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

theorem travel_limitState (s : Cpu) (base pos : Address) :
    Steady s (limitState base pos s) := by
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

theorem travel_countStep (s : Cpu) (base : Address) :
    Travel s (countStep base s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem travel_askStep (s : Cpu) (base : Address) :
    Travel s (askStep base s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem travel_resetPass (s : Cpu) (base : Address) :
    Travel s (resetPass base s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem travel_delayed (s : Cpu) (base : Address) :
    Travel s (delayed base s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem travel_launched (s : Cpu) (base : Address) :
    Travel s (launched base s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem travel_outstandingState (s : Cpu) (base active held : Address) :
    Travel s (outstandingState base active held s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem travel_pendingState (s : Cpu) (base flag : Address) :
    Steady s (pendingState base flag s) := by
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

theorem travel_tally (s : Cpu) (base : Address) :
    Travel s (tally base s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Discv5.LookupAdvance.X86_64
