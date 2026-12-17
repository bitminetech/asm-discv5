import ImportedProofs.Discv5LookupAdvance.RISCV64Walk
noncomputable section

namespace Discv5.LookupAdvance.RISCV64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.RISCV64
open SendMessage (Layout)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

structure Steady (s t : Machine) : Prop extends Travel s t where
  pos : t.regs.get? .x19 = s.regs.get? .x19
  total : t.regs.get? .x18 = s.regs.get? .x18
  held : t.regs.get? .x21 = s.regs.get? .x21

theorem Steady.search {q u : Address} {pos : Nat} (step : Steady s t)
    (h : Searching p base l i code initial pos progress q s) (atPC : t.regs.get? .PC = some u) :
    Searching p base l i code initial pos progress u t :=
  ⟨step.pins h.toIndexed atPC,step.pos.trans h.posReg,step.total.trans h.totalReg,
    step.held.trans h.heldReg⟩

theorem travel_countState (s : Machine) (base pos bound : Address) :
    Steady s (countState base pos bound s) := by
  refine ⟨⟨?_,?_,?_,?_,rfl,?_,?_⟩,?_,?_,?_⟩
  ·
    unfold countState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold countState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · unfold fixedRegs
    unfold countState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · intro known
    unfold countState branchState
    iterate 2 refine Known.putReg ?_ _ _
    iterate 1 refine Known.advance ?_ _ _ _
    exact known
  ·
    unfold countState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold countState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold countState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold countState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold countState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem travel_askState (s : Machine) (base pos bound : Address) :
    Steady s (askState base pos bound s) := by
  refine ⟨⟨?_,?_,?_,?_,rfl,?_,?_⟩,?_,?_,?_⟩
  ·
    unfold askState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold askState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · unfold fixedRegs
    unfold askState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · intro known
    unfold askState branchState
    iterate 2 refine Known.putReg ?_ _ _
    iterate 1 refine Known.advance ?_ _ _ _
    exact known
  ·
    unfold askState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold askState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold askState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold askState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold askState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem travel_probe (s : Machine) (base q : Address) (j : Fin 16) :
    Steady s (probe base q j s) := by
  refine ⟨⟨?_,?_,?_,?_,rfl,?_,?_⟩,?_,?_,?_⟩
  ·
    unfold probe
    iterate 4 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold probe
    iterate 4 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · unfold fixedRegs
    unfold probe
    iterate 4 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    iterate 4 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · intro known
    unfold probe
    iterate 4 refine Known.advance ?_ _ _ _
    exact known
  ·
    unfold probe
    iterate 4 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold probe
    iterate 4 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold probe
    iterate 4 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold probe
    iterate 4 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold probe
    iterate 4 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem travel_seek (s : Machine) (base q : Address) (j : Fin 16) :
    Steady s (seek base q j s) := by
  refine ⟨⟨?_,?_,?_,?_,rfl,?_,?_⟩,?_,?_,?_⟩
  ·
    unfold seek
    iterate 4 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold seek
    iterate 4 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · unfold fixedRegs
    unfold seek
    iterate 4 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    iterate 4 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · intro known
    unfold seek
    iterate 4 refine Known.advance ?_ _ _ _
    exact known
  ·
    unfold seek
    iterate 4 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold seek
    iterate 4 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold seek
    iterate 4 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold seek
    iterate 4 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold seek
    iterate 4 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem travel_nonzeroState (s : Machine) (base flag : Address) :
    Steady s (nonzeroState base flag s) := by
  refine ⟨⟨?_,?_,?_,?_,rfl,?_,?_⟩,?_,?_,?_⟩
  ·
    unfold nonzeroState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold nonzeroState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · unfold fixedRegs
    unfold nonzeroState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · intro known
    unfold nonzeroState branchState
    iterate 2 refine Known.putReg ?_ _ _
    iterate 1 refine Known.advance ?_ _ _ _
    exact known
  ·
    unfold nonzeroState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold nonzeroState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold nonzeroState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold nonzeroState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold nonzeroState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem travel_limitState (s : Machine) (base pos : Address) :
    Steady s (limitState base pos s) := by
  refine ⟨⟨?_,?_,?_,?_,rfl,?_,?_⟩,?_,?_,?_⟩
  ·
    unfold limitState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold limitState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · unfold fixedRegs
    unfold limitState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · intro known
    unfold limitState branchState
    iterate 2 refine Known.putReg ?_ _ _
    iterate 1 refine Known.advance ?_ _ _ _
    exact known
  ·
    unfold limitState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold limitState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold limitState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold limitState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold limitState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem travel_countStep (s : Machine) (base v : Address) :
    Travel s (countStep base v s) := by
  refine ⟨?_,?_,?_,?_,rfl,?_,?_⟩
  ·
    unfold countStep branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold countStep branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · unfold fixedRegs
    unfold countStep branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · intro known
    unfold countStep branchState
    iterate 2 refine Known.putReg ?_ _ _
    iterate 1 refine Known.advance ?_ _ _ _
    exact known
  ·
    unfold countStep branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold countStep branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem travel_askStep (s : Machine) (base v : Address) :
    Travel s (askStep base v s) := by
  refine ⟨?_,?_,?_,?_,rfl,?_,?_⟩
  ·
    unfold askStep branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold askStep branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · unfold fixedRegs
    unfold askStep branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · intro known
    unfold askStep branchState
    iterate 2 refine Known.putReg ?_ _ _
    iterate 1 refine Known.advance ?_ _ _ _
    exact known
  ·
    unfold askStep branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold askStep branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem travel_resetPass (s : Machine) (base : Address) :
    Travel s (resetPass base s) := by
  refine ⟨?_,?_,?_,?_,rfl,?_,?_⟩
  ·
    unfold resetPass
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold resetPass
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · unfold fixedRegs
    unfold resetPass
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · intro known
    unfold resetPass
    iterate 2 refine Known.advance ?_ _ _ _
    exact known
  ·
    unfold resetPass
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold resetPass
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem travel_delayed (s : Machine) (base v : Address) :
    Travel s (delayed base v s) := by
  refine ⟨?_,?_,?_,?_,rfl,?_,?_⟩
  ·
    unfold delayed
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold delayed
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · unfold fixedRegs
    unfold delayed
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · intro known
    unfold delayed
    iterate 1 refine Known.advance ?_ _ _ _
    exact known
  ·
    unfold delayed
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold delayed
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem travel_launched (s : Machine) (base v : Address) :
    Travel s (launched base v s) := by
  refine ⟨?_,?_,?_,?_,rfl,?_,?_⟩
  ·
    unfold launched branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold launched branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · unfold fixedRegs
    unfold launched branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · intro known
    unfold launched branchState
    iterate 2 refine Known.putReg ?_ _ _
    iterate 1 refine Known.advance ?_ _ _ _
    exact known
  ·
    unfold launched branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold launched branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem travel_outstandingState (s : Machine) (base active held : Address) :
    Travel s (outstandingState base active held s) := by
  refine ⟨?_,?_,?_,?_,rfl,?_,?_⟩
  ·
    unfold outstandingState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold outstandingState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · unfold fixedRegs
    unfold outstandingState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · intro known
    unfold outstandingState branchState
    iterate 2 refine Known.putReg ?_ _ _
    iterate 1 refine Known.advance ?_ _ _ _
    exact known
  ·
    unfold outstandingState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold outstandingState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem travel_pendingState (s : Machine) (base flag : Address) :
    Steady s (pendingState base flag s) := by
  refine ⟨⟨?_,?_,?_,?_,rfl,?_,?_⟩,?_,?_,?_⟩
  ·
    unfold pendingState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold pendingState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · unfold fixedRegs
    unfold pendingState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · intro known
    unfold pendingState branchState
    iterate 2 refine Known.putReg ?_ _ _
    iterate 2 refine Known.advance ?_ _ _ _
    exact known
  ·
    unfold pendingState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold pendingState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold pendingState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold pendingState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold pendingState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem travel_tally (s : Machine) (base v : Address) :
    Travel s (tally base v s) := by
  refine ⟨?_,?_,?_,?_,rfl,?_,?_⟩
  ·
    unfold tally
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold tally
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · unfold fixedRegs
    unfold tally
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · intro known
    unfold tally
    iterate 1 refine Known.advance ?_ _ _ _
    exact known
  ·
    unfold tally
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold tally
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

end Discv5.LookupAdvance.RISCV64
