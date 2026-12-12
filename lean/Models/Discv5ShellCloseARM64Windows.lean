import Models.Discv5ShellCloseARM64WindowsImage
import Reference.Discv5ShellCloseWindows
import Std.Tactic.BVDecide

namespace Discv5.ShellClose.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellClose.Windows (Completion Context Request Lifecycle)
open Discv5.ShellNow.ARM64.System (Loaded)

private abbrev g : BitVec 5 → Reg := .gpr

structure ImportTargets where
  close : Address
  cleanup : Address

/-- The native boundary is synchronous. Neither API receives a memory loan.
Native flags, the volatile integer registers and permitted vector bits may
change arbitrarily; x18 and the frame pointer are preserved. -/
structure ReturnState where
  completion : Completion
  scratch : BitVec 5 → BitVec 64
  vectors : BitVec 5 → BitVec 128
  flags : PState
  fpsr : BitVec 32

def ReturnState.finish (c : ReturnState) (s : State) : State :=
  {s with
    pc := s.readReg64 .lr
    regs := ⟨fun i => if i = 0 then
      (c.scratch i).extractLsb' 32 32 ++ c.completion.result
      else if i.toNat < 18 ∨ i = 30 then c.scratch i else s.regs.read i⟩
    vregs := ⟨fun i => if 8 ≤ i.toNat ∧ i.toNat < 16 then
      (c.vectors i).extractLsb' 64 64 ++ (s.vregs.read i).truncate 64 else c.vectors i⟩
    pstate := c.flags, fpsr := c.fpsr}

def frame (s : State) : Region := ⟨s.sp - 64, 64⟩
def context (s : State) : Region := ⟨s.readReg64 .x0, 64⟩
def continuation (s : State) : Address := s.readReg64 .lr

def contextEncoded (address : Address) (s : State) (c : Context) : Prop :=
  s.mem.read64 address = c.slot ∧ s.mem.read64 (address + 16) = c.life.encoding

def codeRegions (s : State) : List Region :=
  [⟨s.pc, words.length * 4⟩, ⟨closePC s.pc, 12⟩, ⟨cleanupPC s.pc, 12⟩]

def importRegions (s : State) : List Region :=
  [⟨closeSlot s.pc, 8⟩, ⟨cleanupSlot s.pc, 8⟩]

structure Entry (imports : ImportTargets) (c : Context) (s : State) : Prop where
  live : s.status = .Running
  bodyLoaded : Loaded words s.pc s.mem
  closeLoaded : Loaded closeThunk (closePC s.pc) s.mem
  cleanupLoaded : Loaded cleanupThunk (cleanupPC s.pc) s.mem
  closeReadable : s.mem.canRead (closeSlot s.pc) 8 = true
  closeValue : s.mem.read64 (closeSlot s.pc) = imports.close
  cleanupReadable : s.mem.canRead (cleanupSlot s.pc) 8 = true
  cleanupValue : s.mem.read64 (cleanupSlot s.pc) = imports.cleanup
  stackAligned : s.sp.toNat % 16 = 0
  enoughStack : 64 ≤ s.sp.toNat
  contextAligned : (context s).base.toNat % 8 = 0
  contextValue : contextEncoded (context s).base s c
  lifecycle : c.Valid
  frameReadable : s.mem.canRead (frame s).base (frame s).size = true
  frameWritable : s.mem.canWrite (frame s).base (frame s).size = true
  contextReadable : s.mem.canRead (context s).base (context s).size = true
  contextWritable : s.mem.canWrite (context s).base (context s).size = true
  valid : ∀ r ∈ codeRegions s ++ importRegions s ++ [frame s, context s], r.Valid
  stable : ∀ r ∈ codeRegions s ++ importRegions s,
    r.Disjoint (frame s) ∧ r.Disjoint (context s)
  frameContextApart : (frame s).Disjoint (context s)
  distinct : imports.close ≠ imports.cleanup ∧ continuation s ≠ imports.close ∧
    continuation s ≠ imports.cleanup
  targetsOutside : ∀ r ∈ codeRegions s ++ importRegions s ++ [frame s, context s],
    ¬r.Contains imports.close ∧ ¬r.Contains imports.cleanup ∧ ¬r.Contains (continuation s)
  targetsAligned : imports.close.toNat % 4 = 0 ∧ imports.cleanup.toNat % 4 = 0 ∧
    (continuation s).toNat % 4 = 0
  targetsExecutable : s.mem.canExec imports.close 4 = true ∧
    s.mem.canExec imports.cleanup 4 = true ∧ s.mem.canExec (continuation s) 4 = true

structure Observation where
  pc : Address
  reads : Option (Address × Nat)
  writes : Option (Address × Nat)
  request : Option Request
  deriving DecidableEq

def observe (s : State) (i : Instr) : Observation :=
  match i with
  | .ldr _ width _ _ mode => ⟨s.pc, some ((evalAddrMode s mode).1, width.bytes), none, none⟩
  | .str width _ mode => ⟨s.pc, none, some ((evalAddrMode s mode).1, width.bytes), none⟩
  | .ldp .W64 false _ _ mode => ⟨s.pc, some ((evalAddrMode s mode).1, 16), none, none⟩
  | .stp .W64 _ _ mode => ⟨s.pc, none, some ((evalAddrMode s mode).1, 16), none⟩
  | _ => ⟨s.pc, none, none, none⟩

structure Replies where
  close : ReturnState
  cleanup : ReturnState

def program (base : Address) : Program := Program.ofWords base words [] noSyscalls

inductive Replay (entry : State) (imports : ImportTargets) (replies : Replies) :
    State → List Observation → List (Request × Completion) → State → Prop
  | nil (s : State) : Replay entry imports replies s [] [] s
  | native {s t u : State} {trace effects} (i : Instr)
      (live : s.status = .Running) (running : s.pc ≠ continuation entry)
      (apart : s.pc ≠ imports.close ∧ s.pc ≠ imports.cleanup)
      (mapped : ∃ r ∈ codeRegions entry, r.Contains s.pc)
      (executable : s.mem.canExec s.pc 4 = true)
      (fetched : decode (s.mem.read32 s.pc) = some i)
      (step : (program entry.pc).evalInst i s = t)
      (tail : Replay entry imports replies t trace effects u) :
      Replay entry imports replies s (observe s i :: trace) effects u
  | close {s u : State} {trace effects}
      (live : s.status = .Running) (pc : s.pc = imports.close)
      (tail : Replay entry imports replies (replies.close.finish s) trace effects u) :
      Replay entry imports replies s
        (⟨s.pc, none, none, some (.closeSocket (s.readReg64 .x0))⟩ :: trace)
        ((.closeSocket (s.readReg64 .x0), replies.close.completion) :: effects) u
  | cleanup {s u : State} {trace effects}
      (live : s.status = .Running) (pc : s.pc = imports.cleanup)
      (tail : Replay entry imports replies (replies.cleanup.finish s) trace effects u) :
      Replay entry imports replies s
        (⟨s.pc, none, none, some .cleanup⟩ :: trace)
        ((.cleanup, replies.cleanup.completion) :: effects) u

def Finished (entry : State) (imports : ImportTargets) (replies : Replies)
    (trace : List Observation) (effects : List (Request × Completion)) (u : State) : Prop :=
  Replay entry imports replies entry trace effects u ∧ u.pc = continuation entry

theorem trace_requests {entry : State} {imports : ImportTargets} {replies : Replies}
    {s u : State} {trace : List Observation} {effects : List (Request × Completion)}
    (run : Replay entry imports replies s trace effects u) :
    trace.filterMap Observation.request = effects.map Prod.fst := by
  induction run with
  | nil => rfl
  | native i _ _ _ _ _ _ _ _ ih =>
    have empty (u : State) : (observe u i).request = none := by
      unfold observe
      split <;> rfl
    simp only [List.filterMap_cons, empty, ih]
  | close _ _ _ ih => simp [ih]
  | cleanup _ _ _ ih => simp [ih]

theorem Replay.uniqueAtContinuation {entry : State} {imports : ImportTargets}
    {replies : Replies} {s t u : State} {lhs rhs : List Observation}
    {leftCalls rightCalls : List (Request × Completion)}
    (distinct : imports.close ≠ imports.cleanup ∧ continuation entry ≠ imports.close ∧
      continuation entry ≠ imports.cleanup)
    (left : Replay entry imports replies s lhs leftCalls t) (leftStop : t.pc = continuation entry)
    (right : Replay entry imports replies s rhs rightCalls u) (rightStop : u.pc = continuation entry) :
    lhs = rhs ∧ leftCalls = rightCalls ∧ t = u := by
  induction left generalizing rhs rightCalls u with
  | nil =>
    cases right with
    | nil => exact ⟨rfl, rfl, rfl⟩
    | native _ _ running _ _ _ _ _ _ => exact False.elim (running leftStop)
    | close _ atAPI _ => exact False.elim (distinct.2.1 (leftStop.symm.trans atAPI))
    | cleanup _ atAPI _ => exact False.elim (distinct.2.2 (leftStop.symm.trans atAPI))
  | native i _ running apart _ _ fetched retired _ ih =>
    cases right with
    | nil => exact False.elim (running rightStop)
    | native other _ _ _ _ _ fetched' retired' tail' =>
      rw [fetched] at fetched'
      have equal := Option.some.inj fetched'
      subst other
      cases retired
      cases retired'
      rcases ih leftStop tail' rightStop with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl⟩
    | close _ atAPI _ => exact False.elim (apart.1 atAPI)
    | cleanup _ atAPI _ => exact False.elim (apart.2 atAPI)
  | close _ atAPI _ ih =>
    cases right with
    | nil => exact False.elim (distinct.2.1 (rightStop.symm.trans atAPI))
    | native _ _ _ apart _ _ _ _ _ => exact False.elim (apart.1 atAPI)
    | close _ _ tail' =>
      rcases ih leftStop tail' rightStop with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl⟩
    | cleanup _ other _ => exact False.elim (distinct.1 (atAPI.symm.trans other))
  | cleanup _ atAPI _ ih =>
    cases right with
    | nil => exact False.elim (distinct.2.2 (rightStop.symm.trans atAPI))
    | native _ _ _ apart _ _ _ _ _ => exact False.elim (apart.2 atAPI)
    | close _ other _ => exact False.elim (distinct.1 (other.symm.trans atAPI))
    | cleanup _ _ tail' =>
      rcases ih leftStop tail' rightStop with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl⟩

theorem native_result (c : ReturnState) (s : State) :
    ((c.finish s).readReg64 .x0).truncate 32 = c.completion.result := by
  simp [ReturnState.finish, State.readReg64, RegFile.read]
  generalize c.completion.result = nativeStatus
  bv_decide

theorem native_context_unchanged (c : ReturnState) (s : State) (base : Address) (context : Context) :
    contextEncoded base (c.finish s) context ↔ contextEncoded base s context := Iff.rfl

end Discv5.ShellClose.ARM64.Windows
