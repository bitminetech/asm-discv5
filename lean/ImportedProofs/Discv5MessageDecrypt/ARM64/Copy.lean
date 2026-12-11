import Proofs.ARM64.ImportedTraceRelation
import ImportedProofs.Discv5MessageDecrypt.ARM64.Schedule
import Proofs.ARM64.ImportedLinearFetch

namespace Discv5.MessageDecrypt.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.Baseline (AccessEvent CallAccess BorrowScope)
open Crypto.ChaCha20.ARM64 (execute)
open Discv5.Copy.ARM64 (Observation Replay AtSite)

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

private theorem observed_instruction (s : State) (op : Instr) :
    (Discv5.Copy.ARM64.observe s op).instruction = op := by
  unfold Discv5.Copy.ARM64.observe
  split <;> rfl

private theorem observed_pc (s : State) (op : Instr) :
    (Discv5.Copy.ARM64.observe s op).pc = s.pc := by
  unfold Discv5.Copy.ARM64.observe
  split <;> rfl

private theorem copy_site (copy : BitVec 64) (i : Fin 12) :
    (Discv5.Copy.ARM64.program copy).fetch (copy + BitVec.ofNat 64 (4 * i.val)) =
      some Discv5.Copy.ARM64.instructions[i.val]! := by
  have small : 4 * i.val < 2^64 := by have := i.isLt; omega
  have reads : ∀ j : Fin 12, (Discv5.Copy.ARM64.program 0).readWordOff (4 * j.val) =
      some Discv5.Copy.ARM64.words[j.val]! := by decide +kernel
  have decodes : ∀ j : Fin 12, decode Discv5.Copy.ARM64.words[j.val]! =
      some Discv5.Copy.ARM64.instructions[j.val]! := by decide +kernel
  have offset : ((copy + BitVec.ofNat 64 (4 * i.val)) -
      (Discv5.Copy.ARM64.program copy).base).toNat = 4 * i.val := by
    change ((copy + BitVec.ofNat 64 (4 * i.val)) - copy).toNat = _
    simpa [address_delta] using small
  have unhooked : (Discv5.Copy.ARM64.program copy).externAt?
      (copy + BitVec.ofNat 64 (4 * i.val)) = none := by
    simp [Discv5.Copy.ARM64.program, Program.ofWords, Program.externAt?, Program.hookAtOff?]
  simp only [Program.fetch, unhooked, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, offset]
  change ((Discv5.Copy.ARM64.program 0).readWordOff (4 * i.val)).bind decode = _
  rw [reads i]
  exact decodes i

private def copyAccess (event : Observation) : AccessEvent where
  reads p := (∃ i, i < 4 ∧ p = event.pc + BitVec.ofNat 64 i) ∨
    ∃ a width, event.read = some (a, width) ∧ ∃ i < width, p = a + BitVec.ofNat 64 i
  writes p := ∃ a width, event.write = some (a, width) ∧ ∃ i < width, p = a + BitVec.ofNat 64 i
  releases _ := False
  changesProtection _ := False

private theorem observed_access (s : State) (op : Instr) (allowed : op ∈ Discv5.Copy.ARM64.instructions) :
    observedAccessEvent (instructionObservation op s) = copyAccess (Discv5.Copy.ARM64.observe s op) := by
  open Discv5.Copy.ARM64 in
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold observedAccessEvent copyAccess
    congr 1
  all_goals funext p
  all_goals
    simp [instructionObservation, Discv5.Copy.ARM64.observe, dataAccesses, evalAddrMode,
      Discv5.Copy.ARM64.compare, Discv5.Copy.ARM64.branchToBytes, Discv5.Copy.ARM64.loadWord,
      Discv5.Copy.ARM64.storeWord, Discv5.Copy.ARM64.subEight, Discv5.Copy.ARM64.wordBack,
      Discv5.Copy.ARM64.branchToRet, Discv5.Copy.ARM64.loadByte, Discv5.Copy.ARM64.storeByte,
      Discv5.Copy.ARM64.subOne, Discv5.Copy.ARM64.byteBack, Discv5.Copy.ARM64.ret, MemWidth.bytes]

def copyEvents (sp stop : BitVec 64) : List Observation → List InstructionObservation
  | [] => []
  | event :: rest =>
      ⟨event.pc, (rest.head?.map Observation.pc).getD stop, sp, sp,
        (event.read.toList.map fun (a, n) => ⟨false, a, n⟩) ++
          (event.write.toList.map fun (a, n) => ⟨true, a, n⟩)⟩ :: copyEvents sp stop rest

set_option linter.unusedSimpArgs false in
private theorem copy_stack (s : State) (op : Instr) (member : op ∈ Discv5.Copy.ARM64.instructions) :
    (execute op s).sp = s.sp := by
  open Discv5.Copy.ARM64 in
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact stack_preserving_sp _ _ rfl
    | simp (config := {decide := true}) [Discv5.Copy.ARM64.loadWord, Discv5.Copy.ARM64.storeWord,
        Discv5.Copy.ARM64.loadByte, Discv5.Copy.ARM64.storeByte, execute, execInstWithSvc, execLdr, execStr,
        checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, apply_ite State.sp,
        State.advancePC, State.setPC, State.setMem, State.setStatus, State.writeReg, State.writeReg64]

private theorem copy_access (s : State) (op : Instr) (member : op ∈ Discv5.Copy.ARM64.instructions) :
    dataAccesses op s =
    ((Discv5.Copy.ARM64.observe s op).read.toList.map fun (a, n) => ⟨false, a, n⟩) ++
      ((Discv5.Copy.ARM64.observe s op).write.toList.map fun (a, n) => ⟨true, a, n⟩) := by
  open Discv5.Copy.ARM64 in
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl

private theorem copy_next_pc {base stop : BitVec 64} {s out : State} {events : List Observation}
    (run : Replay base stop s events out) :
    (events.head?.map Observation.pc).getD out.pc = s.pc := by
  cases run with
  | done => rfl
  | next => exact observed_pc _ _

theorem copy_execution {base copy gcm ret : BitVec 64} {calls : CallWords} {s out : State}
    {events : List Observation} (run : Replay copy ret s events out)
    (sites : ∀ e ∈ events, AtSite copy e) (live : out.status = .Running) :
    ∃ observations, LinkedExecution (imageAt base copy gcm calls) s observations out ∧
      observations.length = events.length ∧
      observations.map observedAccessEvent = events.map copyAccess ∧
      observations = copyEvents s.sp out.pc events := by
  induction run with
  | done state => exact ⟨[], .nil state live, rfl, rfl, rfl⟩
  | @next s out op events running _ fetched tail ih =>
    have atSite := sites _ List.mem_cons_self
    have member := atSite.instruction_mem
    rw [observed_instruction] at member
    have allowed : Operation op := by
      apply Operation.localStep
      open Discv5.Copy.ARM64 in
      simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    obtain ⟨index, pc, instr⟩ := atSite
    rw [observed_pc] at pc
    rw [observed_instruction] at instr
    have static : (imageAt base copy gcm calls .copy).fetch s.pc = some op := by
      rw [pc, instr]
      exact copy_site copy index
    obtain ⟨rest, checked, len, access, canonical⟩ := ih (fun e h => sites e (List.mem_cons_of_mem _ h)) live
    have next : (Discv5.Copy.ARM64.program copy).evalInst op s = execute op s := by
      have same : evalSvc noSyscalls = noSyscalls := by
        funext state
        simp [evalSvc, noSyscalls, State.setStatus]
      change execInstWithSvc (evalSvc noSyscalls) op s = execute op s
      rw [same]
      rfl
    have stack := copy_stack s op member
    have nextPC := copy_next_pc tail
    rw [next] at nextPC canonical
    refine ⟨_, .step allowed running static fetched (next ▸ checked), congrArg Nat.succ len, ?_, ?_⟩
    · simp only [List.map_cons, observed_access _ _ member, access]
    · rw [canonical, stack]
      congr 1
      unfold instructionObservation
      change (⟨s.pc, (execute op s).pc, s.sp, (execute op s).sp, dataAccesses op s⟩ :
        InstructionObservation) = _
      rw [stack, copy_access _ _ member, observed_pc, nextPC]

/-- Use the exact local Copy equality for its concrete execution and contract. -/
theorem copy_call {base gcm : BitVec 64} {calls : CallWords} {s : State}
    (entry : Discv5.Copy.ARM64.Entry s) {scope : BorrowScope}
    (fetchGrant : ∀ p, Discv5.Copy.ARM64.Within s.pc 48 p → scope.protected p)
    (readGrant : ∀ p, Discv5.Copy.ARM64.Within (Discv5.Copy.ARM64.source s) (Discv5.Copy.ARM64.size s) p →
      scope.protected p)
    (writeGrant : ∀ p, Discv5.Copy.ARM64.Within (Discv5.Copy.ARM64.destination s) (Discv5.Copy.ARM64.size s) p →
      scope.exclusive p) :
    ∃ out events native, Discv5.Copy.ARM64.Completed s out events ∧
      LinkedExecution (imageAt base s.pc gcm calls) s native out ∧
      native.length = events.length ∧
      events.length ≤ 5 * Discv5.Copy.ARM64.size s + 4 ∧
      Discv5.Copy.ARM64.kept out = Discv5.Copy.ARM64.kept s ∧
      Discv5.Copy.ARM64.readBytes out.mem (Discv5.Copy.ARM64.destination s) (Discv5.Copy.ARM64.size s) =
        Discv5.Copy.reference (Discv5.Copy.ARM64.readBytes s.mem
          (Discv5.Copy.ARM64.source s) (Discv5.Copy.ARM64.size s)) ∧
      (∀ e ∈ native, CallAccess scope (observedAccessEvent e)) ∧
      (∀ p, ¬Discv5.Copy.ARM64.Within
        (Discv5.Copy.ARM64.destination s) (Discv5.Copy.ARM64.size s) p →
        out.mem.cells p = s.mem.cells p) ∧
      native = copyEvents s.sp (s.readReg64 .lr) (Discv5.Copy.ARM64.callTrace s.pc
        (s.readReg64 .x0) (s.readReg64 .x1) (Discv5.Copy.ARM64.size s)) := by
  let equal := _root_.ARM64.discv5_copy.equal
  obtain ⟨out, events, done, _, _, bound, unique, _⟩ := equal.termination s entry
  obtain ⟨canonical, replay, pc, kept, _, _⟩ := Discv5.Copy.ARM64.wholeCall entry.cursor rfl
  have complete : Discv5.Copy.ARM64.Completed s canonical _ :=
    ⟨replay, pc, (Discv5.Copy.ARM64.kept_status kept).trans entry.cursor.live.running⟩
  obtain ⟨rfl, rfl⟩ := unique _ _ complete
  have sites (e : Observation)
      (seen : e ∈ Discv5.Copy.ARM64.callTrace s.pc (s.readReg64 .x0)
        (s.readReg64 .x1) (Discv5.Copy.ARM64.size s)) : AtSite s.pc e :=
    (Discv5.Copy.ARM64.callFacts seen).1
  obtain ⟨native, run, length, observed, exactEvents⟩ := copy_execution (base := base) (gcm := gcm)
    (calls := calls) replay sites done.2.2
  have safe := equal.memorySafety _ _ _ entry done
  have granted (e : InstructionObservation) (hit : e ∈ native) : CallAccess scope (observedAccessEvent e) := by
    have seen : observedAccessEvent e ∈ native.map observedAccessEvent := List.mem_map_of_mem hit
    rw [observed] at seen
    obtain ⟨event, present, same⟩ := List.mem_map.mp seen
    rw [← same]
    have facts := safe.1 event present
    refine ⟨?_, ?_, fun _ h => h, fun _ h => h⟩
    · intro p touched
      rcases touched with ⟨i, fit, rfl⟩ | ⟨a, width, access, i, fit, rfl⟩
      · exact fetchGrant _ (facts.2.1 i fit).1
      · exact readGrant _ (facts.2.2.1 a width access i fit).1
    · intro p touched
      obtain ⟨a, width, access, i, fit, rfl⟩ := touched
      exact writeGrant _ (facts.2.2.2 a width access i fit).1
  exact ⟨canonical, _, native, done, run, length, bound, (equal.abi _ _ _ entry done).2,
    (equal.reference _ _ _ entry done).2, granted, safe.2.1, pc ▸ exactEvents⟩

end Discv5.MessageDecrypt.ARM64
