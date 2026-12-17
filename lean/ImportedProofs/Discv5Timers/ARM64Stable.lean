import ImportedProofs.Discv5Timers.ARM64Stream

noncomputable section
namespace Discv5.Timers.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)


set_option maxRecDepth 38000
set_option maxHeartbeats 640000

open PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (pushed)

variable {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : State}
variable {op : Op} {j : Nat} {c : Driver l i b allocated code initial}

structure Stable (s t : State) : Prop where
  fixed : fixedRegs t = fixedRegs s

theorem Stable.trans (h : Stable s t) (g : Stable t u) : Stable s u :=
  ⟨g.fixed.trans h.fixed⟩

theorem stable_inspect (base : Word) (q : Request) (now : Word) (s : State) :
    let t := inspectState base now q s
    Stable s t ∧
    t.sp = s.sp ∧
    t.readReg64 (.gpr 19) = s.readReg64 (.gpr 19) ∧
    t.readReg64 (.gpr 20) = s.readReg64 (.gpr 20) ∧
    t.readReg64 (.gpr 21) = s.readReg64 (.gpr 21) ∧
    t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
    t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
    t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28) := by
  dsimp only [inspectState]
  split <;> try split
  all_goals exact ⟨⟨rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem stable_eligible (base : Word) (q : Peer) (now : Word) (s : State) :
    let t := eligibilityState base now q s
    Stable s t := by
  dsimp only [eligibilityState]
  split <;> try split
  all_goals exact ⟨rfl⟩

theorem stable_prefer (base : Word) (table : Word) (i : Input) (j : Nat) (s : State) :
    let t := preferenceState base table i j s
    Stable s t := by
  dsimp only [preferenceState]
  split <;> try split
  all_goals exact ⟨rfl⟩

theorem stable_alarm (base : Word) (i : Input) (s : State) :
    let t := alarmState base i s
    Stable s t := by
  dsimp only [alarmState]
  all_goals exact ⟨rfl⟩

theorem stable_refreshGate (base : Word) (i : Input) (s : State) :
    let t := refreshGateState base i s
    Stable s t := by
  dsimp only [refreshGateState]
  split <;> try split
  all_goals exact ⟨rfl⟩

theorem stable_winner (base : Word) (best : Word) (s : State) :
    let t := noPeerState base best s
    Stable s t := by
  dsimp only [noPeerState]
  all_goals exact ⟨rfl⟩

theorem stable_allocated (base : Word) (v : Word) (s : State) :
    let t := request_startResultState base v s
    Stable s t := by
  dsimp only [request_startResultState]
  all_goals exact ⟨rfl⟩

theorem stable_seed (base : Word) (_state : Word) (s : State) :
    let t := candidatesState base s
    Stable s t := by
  dsimp only [candidatesState]
  all_goals exact ⟨rfl⟩

theorem stable_lookups (base : Word) (_state : Word) (s : State) :
    let t := lookupsState base s
    Stable s t := by
  dsimp only [lookupsState]
  all_goals exact ⟨rfl⟩

theorem stable_begin (base : Word) (_work state now : Word) (s : State) :
    let t := beginState base state now s
    Stable s t := by
  dsimp only [beginState]
  all_goals exact ⟨rfl⟩

theorem stable_pingDeadline (base : Word) (state now : Word) (s : State) :
    let t := pingDeadlineState base state now s
    Stable s t := by
  dsimp only [pingDeadlineState]
  all_goals exact ⟨rfl⟩

theorem stable_refreshDeadline (base : Word) (state now : Word) (s : State) :
    let t := refreshDeadlineState base state now s
    Stable s t := by
  dsimp only [refreshDeadlineState]
  all_goals exact ⟨rfl⟩

theorem stable_mark (base : Word) (node now : Word) (s : State) :
    let t := markState base node now s
    Stable s t := by
  dsimp only [markState]
  all_goals exact ⟨rfl⟩

theorem stable_loopRequest (base : Word) (_n count _next : Word) (s : State) :
    let t := requestLoopState base count s
    Stable s t ∧
    t.sp = s.sp ∧
    t.readReg64 (.gpr 19) = s.readReg64 (.gpr 19) ∧
    t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
    t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28) := by
  dsimp only [requestLoopState]
  all_goals exact ⟨⟨rfl⟩,rfl,rfl,rfl,rfl⟩

theorem stable_loopPeer (base : Word) (_n count _next : Word) (s : State) :
    let t := peerLoopState base count s
    Stable s t ∧
    t.sp = s.sp ∧
    t.readReg64 (.gpr 19) = s.readReg64 (.gpr 19) ∧
    t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
    t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28) := by
  dsimp only [peerLoopState]
  all_goals exact ⟨⟨rfl⟩,rfl,rfl,rfl,rfl⟩

theorem stable_loopLookup (base : Word) (_n count _next : Word) (s : State) :
    let t := lookupLoopState base count s
    Stable s t ∧
    t.sp = s.sp ∧
    t.readReg64 (.gpr 19) = s.readReg64 (.gpr 19) ∧
    t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
    t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28) := by
  dsimp only [lookupLoopState]
  all_goals exact ⟨⟨rfl⟩,rfl,rfl,rfl,rfl⟩

theorem stable_seek (base table : Word) (i : Input) (j : Nat) (s : State) :
    Stable s (seekState base table i j s) := by
  unfold seekState
  dsimp only
  split
  · exact (stable_eligible _ _ _ _).trans (stable_prefer _ _ _ _ _)
  · exact stable_eligible _ _ _ _

end Discv5.Timers.ARM64
