import ImportedProofs.Discv5RandomARM64.BranchTrace

namespace Discv5.Random.ARM64
open Arm64 Crypto.ARM64.Imported Crypto.Baseline
open Discv5.Reseed.ARM64 (Word)

set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

open Discv5.Copy.ARM64 (Observation observe instructions)

def copyAccessEvent (event : Observation) : AccessEvent where
  reads p := (∃ i, i < 4 ∧ p = event.pc + BitVec.ofNat 64 i) ∨
    ∃ a width, event.read = some (a,width) ∧ ∃ i < width, p = a + BitVec.ofNat 64 i
  writes p := ∃ a width, event.write = some (a,width) ∧ ∃ i < width, p = a + BitVec.ofNat 64 i
  releases _ := False
  changesProtection _ := False

def copyData (e : Observation) : List DataAccess :=
  (e.read.map (fun (p,n) => (⟨false,p,n⟩ : DataAccess))).toList ++
    (e.write.map (fun (p,n) => (⟨true,p,n⟩ : DataAccess))).toList

def copyObservations (sp ret : Word) : List Observation → List InstructionObservation
  | [] => []
  | event :: rest =>
    ⟨event.pc, (rest.head?.map (·.pc)).getD ret, sp, sp, copyData event⟩ :: copyObservations sp ret rest

private theorem copy_point (s : State) (op : Instr) : (observe s op).pc = s.pc := by
  unfold observe
  split <;> rfl

private theorem copy_instruction (s : State) (op : Instr) : (observe s op).instruction = op := by
  unfold observe
  split <;> rfl

private theorem copy_observation_parts (s : State) (op : Instr) (allowed : op ∈ instructions) :
    dataAccesses op s = copyData (observe s op) ∧
    (execInstWithSvc noSyscalls op s).sp = s.sp ∧ permittedInstruction op = true := by
  open Discv5.Copy.ARM64 in
  simp only [instructions,List.mem_cons,List.not_mem_nil,or_false] at allowed
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp (config := {decide := true}) [copyData,observe,dataAccesses,evalAddrMode,
    execInstWithSvc,execLdr,execStr,execAddSubImm,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,State.readReg,State.writeReg,MemWidth.bytes,
    Discv5.Copy.ARM64.compare,Discv5.Copy.ARM64.branchToBytes,Discv5.Copy.ARM64.loadWord,
    Discv5.Copy.ARM64.storeWord,Discv5.Copy.ARM64.subEight,Discv5.Copy.ARM64.wordBack,
    Discv5.Copy.ARM64.branchToRet,Discv5.Copy.ARM64.loadByte,Discv5.Copy.ARM64.storeByte,
    Discv5.Copy.ARM64.subOne,Discv5.Copy.ARM64.byteBack,Discv5.Copy.ARM64.ret]
  all_goals repeat' split
  all_goals rfl

private theorem copy_replay_start {copy ret : Word} {s out : State} {events : List Observation}
    (run : Discv5.Copy.ARM64.Replay copy ret s events out) (exit : out.pc = ret) :
    (events.head?.map (·.pc)).getD ret = s.pc := by
  cases run with
  | done => exact exit.symm
  | next _ _ _ _ => exact copy_point _ _

theorem copy_replay_exact {copy ret base : Word} {calls : BranchWords} {s out : State}
    {events : List Observation}
    (run : Discv5.Copy.ARM64.Replay copy ret s events out) (exit : out.pc = ret)
    (allowed : ∀ e ∈ events, e.instruction ∈ instructions) (live : out.status = .Running) :
    Trace (program base calls) s (copyObservations s.sp ret events) out := by
  induction run with
  | done => exact .nil _ live
  | @next s out op rest running _ fetched tail ih =>
    have permitted := allowed _ List.mem_cons_self
    rw [copy_instruction] at permitted
    obtain ⟨data,sp,ok⟩ := copy_observation_parts s op permitted
    have eq := direct_evaluation op s
    have execute : (Discv5.Copy.ARM64.program copy).evalInst op s = execInstWithSvc noSyscalls op s := eq
    have tailPC := copy_replay_start tail exit
    rw [execute] at tailPC
    have next := ih exit (fun e h => allowed e (List.mem_cons_of_mem _ h)) live
    rw [execute,sp] at next
    have word : (program base calls).fetchMem s.mem s.pc = some op := by
      simpa only [Program.fetchMem,no_hooks] using fetched
    have head := Trace.step (.inl (.inl ok)) running word next
    simpa only [copyObservations,copy_point,tailPC,← data,← sp,instructionObservation] using head

private theorem copy_access_projection (e : Observation) (sp next : Word) :
    observedAccessEvent ⟨e.pc,next,sp,sp,copyData e⟩ = copyAccessEvent e := by
  obtain ⟨pc,op,rd,wr⟩ := e
  unfold observedAccessEvent copyAccessEvent
  congr 1
  all_goals funext p
  all_goals rcases rd with _ | ⟨r,rbytes⟩ <;> rcases wr with _ | ⟨w,wbytes⟩
  all_goals simp [copyData]

private theorem copy_access_projection_all (events : List Observation) (sp ret : Word) :
    (copyObservations sp ret events).map observedAccessEvent = events.map copyAccessEvent := by
  induction events with
  | nil => rfl
  | cons e tail ih => simp only [copyObservations,List.map_cons,copy_access_projection,ih]

theorem copy_trace_bounded {base copy : Word} {calls : BranchWords} {s out : State}
    {events : List Discv5.Copy.ARM64.Observation} {borrowed : BorrowScope}
    (a : CopyAuthority base copy s) (ready : Discv5.Copy.ARM64.Entry (copyInput s copy))
    (done : Discv5.Copy.ARM64.Completed (copyInput s copy) out events)
    (image : ∀ p, (copyImage copy).Contains p → borrowed.protected p)
    (source : ∀ p, (digest s).Contains p → borrowed.protected p)
    (dest : ∀ p, (output s).Contains p → borrowed.exclusive p) :
    let seen := copyObservations s.sp (Discv5.Copy.ARM64.continuation (copyInput s copy)) events
    Trace (program base calls) (copyInput s copy) seen out ∧
      (∀ e ∈ seen, CallAccess borrowed (observedAccessEvent e)) := by
  let start := copyInput s copy
  let ret := Discv5.Copy.ARM64.continuation start
  let seen := copyObservations s.sp ret events
  have codePC : start.pc = copy := rfl
  have regs := copy_input_registers s copy
  have safety := (_root_.ARM64.discv5_copy.equal.memorySafety _ _ _ ready done).1
  have path := copy_replay_exact (base := base) (calls := calls) done.1 done.2.1
    (fun e present => (safety e present).1) done.2.2
  change Trace (program base calls) start seen out ∧ _
  refine ⟨by simpa only [regs.stack] using path,?_⟩
  intro e present
  have lifted : observedAccessEvent e ∈ seen.map observedAccessEvent := List.mem_map.mpr ⟨e,present,rfl⟩
  change observedAccessEvent e ∈ (copyObservations s.sp ret events).map observedAccessEvent at lifted
  rw [copy_access_projection_all] at lifted
  obtain ⟨ev,member,eq⟩ := List.mem_map.mp lifted
  rw [← eq]
  obtain ⟨_,fetch,read,write⟩ := safety ev member
  refine ⟨?_, ?_, fun _ h => h, fun _ h => h⟩
  · rintro _ (⟨i,fit,rfl⟩ | ⟨_,_,access,i,fit,rfl⟩)
    · apply image
      exact region_of_within (copyImage copy) a.copyValid (fetch i fit).1
    · apply source
      obtain ⟨j,hj,addr⟩ := (read _ _ access i fit).1
      change _ = start.readReg64 .x1 + BitVec.ofNat 64 j at addr
      rw [regs.source] at addr
      change j < Discv5.Copy.ARM64.size start at hj
      rw [regs.length] at hj
      rw [addr]
      exact caller_region_contains_offset (digest s) a.sourceValid j (lt_of_lt_of_le hj (Nat.min_le_right ..))
  · rintro _ ⟨_,_,access,i,fit,rfl⟩
    apply dest
    obtain ⟨j,hj,addr⟩ := (write _ _ access i fit).1
    change _ = start.readReg64 .x0 + BitVec.ofNat 64 j at addr
    rw [regs.destination] at addr
    change j < Discv5.Copy.ARM64.size start at hj
    rw [regs.length] at hj
    rw [addr]
    exact caller_region_contains_offset (output s) a.outputValid j (lt_of_lt_of_le hj (Nat.min_le_left ..))

end Discv5.Random.ARM64
