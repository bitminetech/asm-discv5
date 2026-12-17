import ImportedProofs.Discv5Timers.RISCV64Stream

noncomputable section
namespace Discv5.Timers.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view Access advanceData)
open Discv5.NodeAdd.RISCV64 (Kept branchState)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.LogDistance.RISCV64 (link)

set_option maxRecDepth 38000
set_option maxHeartbeats 640000

open PacketEncode.RISCV64 (fixedRegs)
open RequestDispatch.RISCV64 (Known)
open Discv5.Bucket.RISCV64 (pushState savedGpr)

variable {p : Placement} {base : Word} {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : Machine}
variable {op : Op} {j : Nat} {c : Driver p base l i b allocated code initial}

structure Stable (s t : Machine) : Prop where
  fixed : fixedRegs t = fixedRegs s
  known : Known s → Known t

theorem Stable.trans (h : Stable s t) (g : Stable t u) : Stable s u :=
  ⟨g.fixed.trans h.fixed,fun k => g.known (h.known k)⟩

theorem saved_branch {pc : Word} (h : Known s) : Known (branchState s pc) :=
  (h.putReg .nextPC pc).putReg .PC pc

theorem saved_word {base u v : Word} {n : SiteIndex} (h : Known s) :
    Known (storedWord p base n s u v) :=
  ((h.putReg .nextPC (fallPC base n)).same (t := Discv5.Bucket.RISCV64.patchWord
    (put s .nextPC (fallPC base n)) (p.physical u) v) rfl).putReg .PC (fallPC base n)

theorem saved_byte {base u v : Word} {n : SiteIndex} (h : Known s) :
    Known (stored8 p base n s u v) :=
  ((h.putReg .nextPC (fallPC base n)).same (t := Discv5.StoreBE.RISCV64.patchRAM
    (put s .nextPC (fallPC base n)) (p.physical u) (v.setWidth 8)) rfl).putReg .PC (fallPC base n)

theorem stable_inspect (base : Word) (q : Request) (now : Word) (s : Machine) :
    let t := inspectState base now q s
    Stable s t ∧
    t.regs.get? .x2 = s.regs.get? .x2 ∧
    t.regs.get? .x9 = s.regs.get? .x9 ∧
    t.regs.get? .x18 = s.regs.get? .x18 ∧
    t.regs.get? .x19 = s.regs.get? .x19 ∧
    t.regs.get? .x20 = s.regs.get? .x20 ∧
    t.regs.get? .x21 = s.regs.get? .x21 ∧
    t.regs.get? .x26 = s.regs.get? .x26 := by
  dsimp only [inspectState]
  split <;> try split
  all_goals
    refine ⟨⟨?_,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals simp (disch := decide) only [fixedRegs,vacantState,liveSlotState,notExpiredState,expiryState,receivedState,seenState,branch_reg,advance_other]
    intro h
    with_reducible repeat first | assumption | apply Known.advance | apply saved_branch | apply saved_word | apply saved_byte

theorem stable_eligible (base : Word) (q : Peer) (now : Word) (s : Machine) :
    let t := eligibilityState base now q s
    Stable s t := by
  dsimp only [eligibilityState]
  split <;> try split
  all_goals
    refine ⟨?_,?_⟩
    all_goals simp (disch := decide) only [fixedRegs,forPeerState,presenceState,isPendingState,pendingState,notDueState,nodeTimeState,branch_reg,advance_other]
    intro h
    with_reducible repeat first | assumption | apply Known.advance | apply saved_branch | apply saved_word | apply saved_byte

theorem stable_prefer (base : Word) (table : Word) (i : Input) (j : Nat) (s : Machine) :
    let t := preferenceState base table i j s
    Stable s t := by
  dsimp only [preferenceState]
  split <;> try split
  all_goals
    refine ⟨?_,?_⟩
    all_goals simp (disch := decide) only [fixedRegs,rememberState,firstChoiceState,noEarlierState,previousState,branch_reg,advance_other]
    intro h
    with_reducible repeat first | assumption | apply Known.advance | apply saved_branch | apply saved_word | apply saved_byte

theorem stable_alarm (base : Word) (i : Input) (s : Machine) :
    let t := alarmState base i s
    Stable s t := by
  dsimp only [alarmState]
  all_goals
    refine ⟨?_,?_⟩
    all_goals simp (disch := decide) only [fixedRegs,checkLaterState,checkTimeState,branch_reg,advance_other]
    intro h
    with_reducible repeat first | assumption | apply Known.advance | apply saved_branch | apply saved_word | apply saved_byte

theorem stable_refreshGate (base : Word) (i : Input) (s : Machine) :
    let t := refreshGateState base i s
    Stable s t := by
  dsimp only [refreshGateState]
  split <;> try split
  all_goals
    refine ⟨?_,?_⟩
    all_goals simp (disch := decide) only [fixedRegs,disabledState,refreshTimeState,waitingState,branch_reg,advance_other]
    intro h
    with_reducible repeat first | assumption | apply Known.advance | apply saved_branch | apply saved_word | apply saved_byte

theorem stable_winner (base : Word) (best : Word) (s : Machine) :
    let t := noPeerState base best s
    Stable s t := by
  dsimp only [noPeerState]
  all_goals
    refine ⟨?_,?_⟩
    · simp (disch := decide) only [fixedRegs,branch_reg]
    intro h
    with_reducible repeat first | assumption | apply Known.advance | apply saved_branch | apply saved_word | apply saved_byte

theorem stable_allocated (base : Word) (v : Word) (s : Machine) :
    let t := request_startResultState base v s
    Stable s t := by
  dsimp only [request_startResultState]
  all_goals
    refine ⟨?_,?_⟩
    · simp (disch := decide) only [fixedRegs,branch_reg]
    intro h
    with_reducible repeat first | assumption | apply Known.advance | apply saved_branch | apply saved_word | apply saved_byte

theorem stable_seed (base : Word) (state : Word) (s : Machine) :
    let t := candidatesState base state s
    Stable s t := by
  dsimp only [candidatesState]
  all_goals
    refine ⟨?_,?_⟩
    · simp (disch := decide) only [fixedRegs,advance_other]
    intro h
    with_reducible repeat first | assumption | apply Known.advance | apply saved_branch | apply saved_word | apply saved_byte

theorem stable_lookups (base : Word) (state : Word) (s : Machine) :
    let t := lookupsState base state s
    Stable s t := by
  dsimp only [lookupsState]
  all_goals
    refine ⟨?_,?_⟩
    · simp (disch := decide) only [fixedRegs,advance_other]
    intro h
    with_reducible repeat first | assumption | apply Known.advance | apply saved_branch | apply saved_word | apply saved_byte

theorem stable_begin (base : Word) (work state now : Word) (s : Machine) :
    let t := beginState base work state now s
    Stable s t := by
  dsimp only [beginState]
  all_goals
    refine ⟨?_,?_⟩
    all_goals simp (disch := decide) only [fixedRegs,requestsState,readClockState,readStateState,setupCall,advance_other]
    intro h
    with_reducible repeat first | assumption | apply Known.advance | apply saved_branch | apply saved_word | apply saved_byte

theorem stable_pingDeadline (p : Placement) (base : Word) (state now : Word) (s : Machine) :
    let t := pingDeadlineState p base state now s
    Stable s t := by
  dsimp only [pingDeadlineState]
  all_goals
    refine ⟨?_,?_⟩
    all_goals simp (disch := decide) only [fixedRegs,saveCheckState,plusSecondState,stored_reg,advance_other]
    intro h
    with_reducible repeat first | assumption | apply Known.advance | apply saved_branch | apply saved_word | apply saved_byte

theorem stable_refreshDeadline (p : Placement) (base : Word) (state now : Word) (s : Machine) :
    let t := refreshDeadlineState p base state now s
    Stable s t := by
  dsimp only [refreshDeadlineState]
  all_goals
    refine ⟨?_,?_⟩
    all_goals simp (disch := decide) only [fixedRegs,writeRefreshState,nextRefreshState,stored_reg,advance_other]
    intro h
    with_reducible repeat first | assumption | apply Known.advance | apply saved_branch | apply saved_word | apply saved_byte

theorem stable_mark (p : Placement) (base : Word) (node now : Word) (s : Machine) :
    let t := markState p base node now s
    Stable s t := by
  dsimp only [markState]
  all_goals
    refine ⟨?_,?_⟩
    all_goals simp (disch := decide) only [fixedRegs,retryState,addDelayState,markFlag,setPendingState,busyState,set_reg,stored_reg,advance_other]
    intro h
    with_reducible repeat first | assumption | apply Known.advance | apply saved_branch | apply saved_word | apply saved_byte

theorem stable_loopRequest (base : Word) (n count next : Word) (s : Machine) :
    let t := moreRequestsState base next (nextRequestState base n count s)
    Stable s t ∧
    t.regs.get? .x2 = s.regs.get? .x2 ∧
    t.regs.get? .x9 = s.regs.get? .x9 ∧
    t.regs.get? .x20 = s.regs.get? .x20 ∧
    t.regs.get? .x26 = s.regs.get? .x26 := by
  dsimp only [moreRequestsState]
  all_goals
    refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
    all_goals simp (disch := decide) only [fixedRegs,nextRequestState,branch_reg,advance_other]
    intro h
    with_reducible repeat first | assumption | apply Known.advance | apply saved_branch | apply saved_word | apply saved_byte

theorem stable_loopPeer (base : Word) (n count next : Word) (s : Machine) :
    let t := morePeersState base next (nextPeerState base n count s)
    Stable s t ∧
    t.regs.get? .x2 = s.regs.get? .x2 ∧
    t.regs.get? .x9 = s.regs.get? .x9 ∧
    t.regs.get? .x20 = s.regs.get? .x20 ∧
    t.regs.get? .x26 = s.regs.get? .x26 := by
  dsimp only [morePeersState]
  all_goals
    refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
    all_goals simp (disch := decide) only [fixedRegs,nextPeerState,branch_reg,advance_other]
    intro h
    with_reducible repeat first | assumption | apply Known.advance | apply saved_branch | apply saved_word | apply saved_byte

theorem stable_loopLookup (base : Word) (n count next : Word) (s : Machine) :
    let t := moreLookupsState base next (nextLookupState base n count s)
    Stable s t ∧
    t.regs.get? .x2 = s.regs.get? .x2 ∧
    t.regs.get? .x9 = s.regs.get? .x9 ∧
    t.regs.get? .x20 = s.regs.get? .x20 ∧
    t.regs.get? .x26 = s.regs.get? .x26 := by
  dsimp only [moreLookupsState]
  all_goals
    refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
    all_goals simp (disch := decide) only [fixedRegs,nextLookupState,branch_reg,advance_other]
    intro h
    with_reducible repeat first | assumption | apply Known.advance | apply saved_branch | apply saved_word | apply saved_byte

theorem stable_seek (base table : Word) (i : Input) (j : Nat) (s : Machine) :
    Stable s (seekState base table i j s) := by
  unfold seekState
  dsimp only
  split
  · exact (stable_eligible _ _ _ _).trans (stable_prefer _ _ _ _ _)
  · exact stable_eligible _ _ _ _

end Discv5.Timers.RISCV64
