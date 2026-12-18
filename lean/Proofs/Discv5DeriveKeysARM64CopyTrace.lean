import Proofs.Discv5DeriveKeysARM64Calls

namespace Discv5.DeriveKeys.ARM64

open Arm64
open Crypto.ARM64.Imported
open Discv5.Copy.ARM64 (Observation observe Replay instructions)

def copyData (e : Observation) : List DataAccess :=
  e.read.toList.map (fun a => ⟨false, a.1, a.2⟩) ++
    e.write.toList.map (fun a => ⟨true, a.1, a.2⟩)

def nextAddress (last : Address) : List Observation → Address
  | [] => last
  | e :: _ => e.pc

def copyEvents (sp last : Address) : List Observation → List InstructionObservation
  | [] => []
  | e :: es => ⟨e.pc, nextAddress last es, sp, sp, copyData e⟩ :: copyEvents sp last es

theorem copyEvents_length (sp last : Address) (es : List Observation) :
    (copyEvents sp last es).length = es.length := by
  induction es <;> simp_all [copyEvents]

private theorem op_fields (s : State) (op : Instr) :
    (observe s op).pc = s.pc ∧ (observe s op).instruction = op := by
  unfold observe
  split <;> exact ⟨rfl, rfl⟩

private theorem next_pc {base link : Address} {s t : State} {events : List Observation}
    (h : Replay base link s events t) : nextAddress t.pc events = s.pc := by
  cases h with
  | done => rfl
  | next => exact (op_fields _ _).1

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem copy_local (s : State) {op : Instr} (member : op ∈ instructions) :
    permittedInstruction op = true ∧
    copyData (observe s op) = dataAccesses op s ∧
    (execInstWithSvc noSyscalls op s).sp = s.sp := by
  open Discv5.Copy.ARM64 in
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals refine ⟨rfl, rfl, ?_⟩
  all_goals try exact stack_preserving_sp _ _ (by decide +kernel)
  all_goals simp only [Discv5.Copy.ARM64.loadWord, Discv5.Copy.ARM64.loadByte, Discv5.Copy.ARM64.storeWord,
    Discv5.Copy.ARM64.storeByte, execInstWithSvc, execLdr, execStr, evalAddrMode]
  all_goals repeat' split
  all_goals rfl

variable {layout : LinkLayout} {base : Address} {s t u : State}

theorem copy_trace {copy link : Address} {events : List Observation}
    (ran : Replay copy link s events t)
    (allowed : ∀ e ∈ events, e.instruction ∈ instructions) :
    FetchedTrace (program base layout) s (copyEvents s.sp t.pc events) t := by
  induction ran with
  | done => exact .nil _
  | @next start out op tail live _ fetched rest ih =>
    have member := allowed _ List.mem_cons_self
    rw [(op_fields _ _).2] at member
    obtain ⟨ok, data, sp⟩ := copy_local start member
    have more := ih fun e h => allowed e (List.mem_cons_of_mem _ h)
    have eval : (Discv5.Copy.ARM64.program copy).evalInst op start =
        execInstWithSvc noSyscalls op start := wrapper_eval base layout op start
    have code : (program base layout).fetchMem start.mem start.pc = some op := fetched
    have next := next_pc rest
    rw [eval] at more next
    rw [sp] at more
    rw [copyEvents, (op_fields _ _).1, next, data]
    have first := FetchedTrace.cons (.localStep ((Bool.or_eq_true _ _).mpr (.inl ok))) live code
      ((wrapper_eval base layout op start).symm ▸ more)
    simpa only [instructionObservation, sp] using first

theorem Transfer.trace {piece : Piece} {events : List Observation}
    (move : Transfer layout piece s t u events) :
    FetchedTrace (program s.pc layout) (moveEntry layout piece s t)
      (copyEvents (frameSP s) (resumePC piece s) events) u := by
  have done := move.native
  have allowed := (_root_.ARM64.discv5_copy.equal.effects _ _ _ done.entry done.run).2
  have sp : (moveEntry layout piece s t).sp = frameSP s := move.moved.ready.active.stack
  rw [← sp, ← done.pc]
  exact copy_trace done.run.1 allowed

end Discv5.DeriveKeys.ARM64
