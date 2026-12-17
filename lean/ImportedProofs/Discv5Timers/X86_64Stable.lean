import ImportedProofs.Discv5Timers.X86_64Stream

noncomputable section
namespace Discv5.Timers.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)
open Crypto.X86_64 (byteView byteView_read64)

set_option maxRecDepth 38000
set_option maxHeartbeats 640000

open PacketEncode.X86_64 (fixedRegs)

variable {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : Cpu}
variable {op : Op} {j : Nat} {c : Driver l i b allocated code initial}

structure Stable (s t : Cpu) : Prop where
  fixed : fixedRegs t = fixedRegs s

theorem Stable.trans (h : Stable s t) (g : Stable t u) : Stable s u :=
  ⟨g.fixed.trans h.fixed⟩

theorem stable_inspect (base : Word) (q : Request) (now : Word) (s : Cpu) :
    let t := inspectState base now q s
    Stable s t ∧
    t.regs.rsp = s.regs.rsp ∧
    t.regs.rbx = s.regs.rbx ∧
    t.regs.rbp = s.regs.rbp ∧
    t.regs.r12 = s.regs.r12 ∧
    t.regs.r13 = s.regs.r13 ∧
    t.regs.r14 = s.regs.r14 ∧
    t.regs.r15 = s.regs.r15 := by
  dsimp only [inspectState]
  split <;> try split
  all_goals exact ⟨⟨rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem stable_eligible (base : Word) (q : Peer) (now : Word) (s : Cpu) :
    let t := eligibilityState base now q s
    Stable s t := by
  dsimp only [eligibilityState]
  split <;> try split
  all_goals exact ⟨rfl⟩

theorem stable_prefer (base : Word) (table : Word) (i : Input) (j : Nat) (s : Cpu) :
    let t := preferenceState base table i j s
    Stable s t := by
  dsimp only [preferenceState]
  split <;> try split
  all_goals exact ⟨rfl⟩

theorem stable_alarm (base : Word) (i : Input) (s : Cpu) :
    let t := alarmState base i s
    Stable s t := by
  dsimp only [alarmState]
  all_goals exact ⟨rfl⟩

theorem stable_refreshGate (base : Word) (i : Input) (s : Cpu) :
    let t := refreshGateState base i s
    Stable s t := by
  dsimp only [refreshGateState]
  split <;> try split
  all_goals exact ⟨rfl⟩

theorem stable_winner (base : Word) (best : Word) (s : Cpu) :
    let t := noPeerState base best s
    Stable s t := by
  dsimp only [noPeerState]
  all_goals exact ⟨rfl⟩

theorem stable_allocated (base : Word) (v : Word) (s : Cpu) :
    let t := request_startResultState base v s
    Stable s t := by
  dsimp only [request_startResultState]
  all_goals exact ⟨rfl⟩

theorem stable_seed (base : Word) (_state : Word) (s : Cpu) :
    let t := candidatesState base s
    Stable s t := by
  constructor
  simp only [fixedRegs,Crypto.X86_64.platformState,candidatesState,Discv5.ChallengeFind.X86_64.zeroRegister,movePC]
  rfl

theorem stable_lookups (base : Word) (_state : Word) (s : Cpu) :
    let t := lookupsState base s
    Stable s t := by
  constructor
  simp only [fixedRegs,Crypto.X86_64.platformState,lookupsState,movePC]

theorem stable_begin (base : Word) (_work state now : Word) (s : Cpu) :
    let t := beginState base state now s
    Stable s t := by
  dsimp only [beginState]
  all_goals exact ⟨rfl⟩

theorem stable_pingDeadline (base : Word) (state now : Word) (s : Cpu) :
    let t := pingDeadlineState base state now s
    Stable s t := by
  dsimp only [pingDeadlineState]
  all_goals exact ⟨rfl⟩

theorem stable_refreshDeadline (base : Word) (state now : Word) (s : Cpu) :
    let t := refreshDeadlineState base state now s
    Stable s t := by
  dsimp only [refreshDeadlineState]
  all_goals exact ⟨rfl⟩

theorem stable_mark (base : Word) (node now : Word) (s : Cpu) :
    let t := markState base node now s
    Stable s t := by
  constructor
  simp only [fixedRegs,Crypto.X86_64.platformState,markState,retryState,putWord,addDelayState,movePC,markFlag,setPendingState,putOctet]

theorem stable_loopRequest (base : Word) (_n count _next : Word) (s : Cpu) :
    let t := requestLoopState base count s
    Stable s t ∧
    t.regs.rsp = s.regs.rsp ∧
    t.regs.rbx = s.regs.rbx ∧
    t.regs.r13 = s.regs.r13 ∧
    t.regs.r15 = s.regs.r15 := by
  refine ⟨⟨?_⟩,?_,?_,?_,?_⟩
  · simp only [fixedRegs,Crypto.X86_64.platformState,requestLoopState,Cpu.setRip,decRegister,addRegister]
    rfl
  all_goals simp only [requestLoopState,Cpu.setRip,decRegister,addRegister,Regs.set]

theorem stable_loopPeer (base : Word) (_n count _next : Word) (s : Cpu) :
    let t := peerLoopState base count s
    Stable s t ∧
    t.regs.rsp = s.regs.rsp ∧
    t.regs.rbx = s.regs.rbx ∧
    t.regs.r13 = s.regs.r13 ∧
    t.regs.r15 = s.regs.r15 := by
  refine ⟨⟨?_⟩,?_,?_,?_,?_⟩
  · simp only [fixedRegs,Crypto.X86_64.platformState,peerLoopState,Cpu.setRip,decRegister,addRegister]
    rfl
  all_goals simp only [peerLoopState,Cpu.setRip,decRegister,addRegister,Regs.set]

theorem stable_loopLookup (base : Word) (_n count _next : Word) (s : Cpu) :
    let t := lookupLoopState base count s
    Stable s t ∧
    t.regs.rsp = s.regs.rsp ∧
    t.regs.rbx = s.regs.rbx ∧
    t.regs.r13 = s.regs.r13 ∧
    t.regs.r15 = s.regs.r15 := by
  refine ⟨⟨?_⟩,?_,?_,?_,?_⟩
  · simp only [fixedRegs,Crypto.X86_64.platformState,lookupLoopState,Cpu.setRip,decRegister,addRegister]
    rfl
  all_goals simp only [lookupLoopState,Cpu.setRip,decRegister,addRegister,Regs.set]

theorem stable_seek (base table : Word) (i : Input) (j : Nat) (s : Cpu) :
    Stable s (seekState base table i j s) := by
  unfold seekState
  dsimp only
  split
  · exact (stable_eligible _ _ _ _).trans (stable_prefer _ _ _ _ _)
  · exact stable_eligible _ _ _ _

end Discv5.Timers.X86_64
