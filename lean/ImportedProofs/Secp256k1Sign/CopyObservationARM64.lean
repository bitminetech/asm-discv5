import ImportedProofs.Secp256k1Sign.NativeARM64

namespace Discv5.IDSign.ARM64
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000
open Discv5.IDVerify.ARM64 (FetchedTrace)


open Arm64 Crypto.ARM64.Imported
open Crypto.ARM64.Linked (Operation)

namespace CopyObservation

abbrev Observation := Discv5.Copy.ARM64.Observation

def accessList (e : Observation) : List DataAccess :=
  (e.read.toList.map fun (p, n) => ⟨false, p, n⟩) ++
    (e.write.toList.map fun (p, n) => ⟨true, p, n⟩)

def physical (sp continuation : BitVec 64) : List Observation → List InstructionObservation
  | [] => []
  | e :: rest =>
    ⟨e.pc, (rest.head?.map (·.pc)).getD continuation, sp, sp, accessList e⟩ ::
      physical sp continuation rest

private theorem identity (s : State) (op : Instr) : (Discv5.Copy.ARM64.observe s op).instruction = op := by
  unfold Discv5.Copy.ARM64.observe
  split <;> rfl

private theorem location (s : State) (op : Instr) : (Discv5.Copy.ARM64.observe s op).pc = s.pc := by
  unfold Discv5.Copy.ARM64.observe
  split <;> rfl

private theorem current {base link : BitVec 64} {s t : State} {events : List Observation}
    (run : Discv5.Copy.ARM64.Replay base link s events t) :
    (events.head?.map (·.pc)).getD t.pc = s.pc := by
  cases run with
  | done => rfl
  | next => exact location _ _

private theorem data (s : State) {op : Instr} (member : op ∈ Discv5.Copy.ARM64.instructions) :
    dataAccesses op s = accessList (Discv5.Copy.ARM64.observe s op) := by
  open Discv5.Copy.ARM64 in
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem stack_kept (s : State) {op : Instr} (member : op ∈ Discv5.Copy.ARM64.instructions) :
    (execInstWithSvc noSyscalls op s).sp = s.sp := by
  open Discv5.Copy.ARM64 in
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · change (if ConditionHolds .CC s.pstate then s.setPC (s.pc + 20) else s.advancePC).sp = s.sp
    split <;> rfl
  · simp only [Discv5.Copy.ARM64.loadWord, execInstWithSvc, execLdr, evalAddrMode]
    split <;> first | rfl | (split <;> rfl)
  · simp only [Discv5.Copy.ARM64.storeWord, execInstWithSvc, execStr, evalAddrMode]
    split <;> first | rfl | (split <;> rfl)
  · change ((Discv5.Copy.ARM64.program 0).evalInst Discv5.Copy.ARM64.subEight s).sp = s.sp
    rw [Discv5.Copy.ARM64.subEight_effect]
    rfl
  · change ((Discv5.Copy.ARM64.program 0).evalInst Discv5.Copy.ARM64.wordBack s).sp = s.sp
    rw [Discv5.Copy.ARM64.wordBack_effect]
    rfl
  · change ((Discv5.Copy.ARM64.program 0).evalInst Discv5.Copy.ARM64.branchToRet s).sp = s.sp
    rw [Discv5.Copy.ARM64.branchByte_effect]
    split <;> rfl
  · simp only [Discv5.Copy.ARM64.loadByte, execInstWithSvc, execLdr, evalAddrMode]
    split <;> first | rfl | (split <;> rfl)
  · simp only [Discv5.Copy.ARM64.storeByte, execInstWithSvc, execStr, evalAddrMode]
    split <;> first | rfl | (split <;> rfl)
  · change ((Discv5.Copy.ARM64.program 0).evalInst Discv5.Copy.ARM64.subOne s).sp = s.sp
    rw [Discv5.Copy.ARM64.subOne_effect]
    rfl
  · change ((Discv5.Copy.ARM64.program 0).evalInst Discv5.Copy.ARM64.byteBack s).sp = s.sp
    rw [Discv5.Copy.ARM64.byteBack_effect]
    rfl
  · rfl

private theorem localOperation {op : Instr} (member : op ∈ Discv5.Copy.ARM64.instructions) :
    Operation op := by
  apply Operation.localStep
  open Discv5.Copy.ARM64 in
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem replay {base copy link : BitVec 64} {layout : LinkLayout} {s t : State} {events : List Observation}
    (run : Discv5.Copy.ARM64.Replay copy link s events t)
    (allowed : ∀ e ∈ events, e.instruction ∈ Discv5.Copy.ARM64.instructions) :
    FetchedTrace (program base layout) s (physical s.sp t.pc events) t := by
  induction run with
  | done => exact .nil _
  | @next initial out op rest live away fetched tail ih =>
    have member := allowed _ List.mem_cons_self
    rw [identity] at member
    have later := ih (fun e h => allowed e (List.mem_cons_of_mem _ h))
    have equalEval : (Discv5.Copy.ARM64.program copy).evalInst op initial =
        execInstWithSvc noSyscalls op initial :=
      (show (Discv5.Copy.ARM64.program copy).evalInst op initial =
        (program base layout).evalInst op initial from rfl).trans (wrapper_eval base layout op initial)
    have curr := current tail
    rw [equalEval] at curr later
    rw [stack_kept _ member] at later
    have raw : (program base layout).fetchMem initial.mem initial.pc = some op := fetched
    have event : instructionObservation op initial =
        ⟨(Discv5.Copy.ARM64.observe initial op).pc,
          (rest.head?.map (·.pc)).getD out.pc, initial.sp, initial.sp,
          accessList (Discv5.Copy.ARM64.observe initial op)⟩ := by
      unfold instructionObservation
      dsimp only
      rw [location, curr, stack_kept _ member, data _ member]
    rw [physical, ← event]
    exact .cons (localOperation member) live raw ((wrapper_eval base layout op initial).symm ▸ later)

end CopyObservation

end Discv5.IDSign.ARM64
