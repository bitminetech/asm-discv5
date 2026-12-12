import ImportedProofs.Discv5ChallengeNew.ARM64.Native
import Proofs.Discv5NodeAddARM64LoanRetire

namespace Discv5.ChallengeNew.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Baseline (AccessEvent CallAccess BorrowScope)
open Copy.ARM64 (Observation)

set_option maxRecDepth 12000

theorem wrapper_unhooked (base p : Word) : (program base).externAt? p = none := by
  simp [program, Program.ofWords, Program.externAt?, Program.hookAtOff?]

theorem fetch_from_unhooked {base : Word} {image : Program} {s : State} {i : Instr}
    (unhooked : image.externAt? s.pc = none) (fetch : image.fetchMem s.mem s.pc = some i) :
    (program base).fetchMem s.mem s.pc = some i := by
  simpa only [Program.fetchMem, unhooked, wrapper_unhooked] using fetch

private theorem copy_operation {op : Instr} (member : op ∈ Copy.ARM64.instructions) :
    Operation op := by
  have checked : Copy.ARM64.instructions.all Crypto.Poly1305.ARM64.localInstruction = true := by decide +kernel
  exact .localStep (List.all_eq_true.mp checked _ member)

private theorem copy_observed_opcode (u : State) (op : Instr) :
    (Copy.ARM64.observe u op).instruction = op := by
  unfold Copy.ARM64.observe
  split <;> rfl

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

theorem copy_replay {base child ret : Word} {s t : State} {trace : List Copy.ARM64.Observation}
    (actual : Copy.ARM64.Replay child ret s trace t)
    (ops : ∀ e ∈ trace, e.instruction ∈ Copy.ARM64.instructions) :
    ∃ events, Replay base s events t ∧ events.length = trace.length ∧
      events.map observedAccessEvent = trace.map copyAccess ∧
      events.map InstructionObservation.pc = trace.map Copy.ARM64.Observation.pc := by
  induction actual with
  | done _ => exact ⟨[], .nil _, rfl, rfl, rfl⟩
  | @next u finish op trail live away fetched tail ih =>
    obtain ⟨events, replay, count, accesses, points⟩ := ih (fun e seen => ops e (List.mem_cons_of_mem _ seen))
    have source : (Copy.ARM64.program child).externAt? u.pc = none := by
      simp [Copy.ARM64.program, Program.ofWords, Program.externAt?, Program.hookAtOff?]
    have moved : (program base).evalInst op u = (Copy.ARM64.program child).evalInst op u := rfl
    have member := ops _ List.mem_cons_self
    rw [copy_observed_opcode] at member
    exact ⟨instructionObservation op u :: events,
      .retire (copy_operation member) live (fetch_from_unhooked source fetched) (moved.symm ▸ replay), by simp [count],
      by simp only [List.map_cons, observed_access _ _ member, accesses], by
        simp only [List.map_cons, points]
        congr 1
        unfold Copy.ARM64.observe
        split <;> rfl⟩

theorem copy_access_granted {u : State} {event : Observation} {grant : BorrowScope}
    (facts : Copy.ARM64.Granted u event)
    (fetchGrant : ∀ p, Copy.ARM64.Within u.pc 48 p → grant.protected p)
    (readGrant : ∀ p, Copy.ARM64.Within (Copy.ARM64.source u) (Copy.ARM64.size u) p → grant.protected p)
    (writeGrant : ∀ p, Copy.ARM64.Within (Copy.ARM64.destination u) (Copy.ARM64.size u) p → grant.exclusive p) :
    CallAccess grant (copyAccess event) := by
  refine ⟨?_, ?_, fun _ h => h, fun _ h => h⟩
  · intro p touched
    rcases touched with ⟨i, fit, rfl⟩ | ⟨a, width, access, i, fit, rfl⟩
    · exact fetchGrant _ (facts.2.1 i fit).1
    · exact readGrant _ (facts.2.2.1 a width access i fit).1
  · intro p touched
    obtain ⟨a, width, access, i, fit, rfl⟩ := touched
    exact writeGrant _ (facts.2.2.2 a width access i fit).1

theorem random_replay {base child : Word} {calls : Random.ARM64.BranchWords}
    {s t : State} {events : List InstructionObservation}
    (actual : Random.ARM64.Trace (Random.ARM64.program child calls) s events t) :
    Replay base s events t := by
  induction actual with
  | nil _ _ => exact .nil _
  | @step u finish op trail admitted live fetched tail ih =>
    have source : (Random.ARM64.program child calls).externAt? u.pc = none := by
      simp [Random.ARM64.program, Program.ofWords, Program.externAt?, Program.hookAtOff?]
    have allow : Operation op := by
      rcases admitted with (simple | ⟨delta, rfl⟩) | rfl
      · exact .localStep (by simp [Crypto.Poly1305.ARM64.localInstruction, simple])
      · exact .branchLink _
      · exact .localStep (by decide)
    exact .retire allow live (fetch_from_unhooked source fetched) ((wrapper_eval base op u).symm ▸ ih)

private theorem store_operation {op : Instr} (member : op ∈ StoreBE.ARM64.instructions) :
    Operation op := by
  simp only [StoreBE.ARM64.instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact .localStep (by decide) | exact .binary _ _ _ _ _

def storeAccess (event : StoreBE.ARM64.Observation) : AccessEvent where
  reads p := ∃ j, j < 4 ∧ p = event.fetch + BitVec.ofNat 64 j
  writes p := event.write = some p
  releases _ := False
  changesProtection _ := False

private theorem store_observed_access (child : Word) (s : State) (op : Instr)
    (fetched : (StoreBE.ARM64.program child).fetchMem s.mem s.pc = some op)
    (member : op ∈ StoreBE.ARM64.instructions) :
    observedAccessEvent (instructionObservation op s) =
      storeAccess (StoreBE.ARM64.observation (StoreBE.ARM64.program child) s) := by
  simp only [StoreBE.ARM64.instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals unfold observedAccessEvent storeAccess
  all_goals congr 1
  all_goals funext p
  all_goals
    simp [instructionObservation, dataAccesses, StoreBE.ARM64.observation, fetched,
      StoreBE.ARM64.observedWrite, evalAddrMode, MemWidth.bytes, Nat.lt_one_iff]
  exact eq_comm


theorem store_replay {base child : Word} {s t : State} {count : Nat}
    {trace : List StoreBE.ARM64.Observation}
    (actual : StoreBE.ARM64.Retires (StoreBE.ARM64.program child) count trace s t)
    (allowed : ∀ e ∈ trace, e.leaf = true) :
    ∃ events, Replay base s events t ∧ events.length = count ∧
      events.map observedAccessEvent = trace.map storeAccess ∧
      events.map InstructionObservation.pc = trace.map StoreBE.ARM64.Observation.fetch := by
  induction actual with
  | refl _ => exact ⟨[], .nil _, rfl, rfl, rfl⟩
  | @step before after finish n trail current next ih =>
    have source (p : Word) : (StoreBE.ARM64.program child).externAt? p = none := by
      simp [StoreBE.ARM64.program, Program.ofWords, Program.externAt?, Program.hookAtOff?]
    obtain ⟨events, replay, count, accesses, points⟩ := ih fun e seen => allowed e (List.mem_cons_of_mem _ seen)
    cases current with
    | exec live fetch =>
      have adm := fetch_from_unhooked (base := base) (source before.pc) fetch
      have head := allowed _ List.mem_cons_self
      simp [StoreBE.ARM64.observation, fetch] at head
      exact ⟨_, .retire (store_operation head) live adm replay, by simp [count],
        by simp only [List.map_cons, store_observed_access _ _ _ fetch head, accesses], by
          simp only [List.map_cons, points]
          rfl⟩
    | halt_unmapped live missing _ =>
      have head := allowed _ List.mem_cons_self
      simp [StoreBE.ARM64.observation, missing] at head
    | extern _ atHook _ _ => rw [source] at atHook; contradiction
    | extern_fault _ atHook _ => rw [source] at atHook; contradiction

private theorem find_eval {base child : Word} {s : State} {op : Instr}
    (allowed : NodeFind.ARM64.hasLocalEffectsOnly op = true) :
    (program base).evalInst op s = (NodeFind.ARM64.program child).evalInst op s := by
  cases op <;> first | rfl | cases allowed

private theorem find_operation {op : Instr}
    (classed : NodeAdd.ARM64.byteWordTraceInstruction op = true) : Operation op := by
  have supported := (Bool.and_eq_true_iff.mp classed).2
  have kind := (Bool.and_eq_true_iff.mp supported).1
  cases op <;> simp only [NodeAdd.ARM64.supportedKind, Bool.false_eq_true] at kind
  all_goals first
    | exact .localStep (by rfl)
    | exact .branchLink _
    | exact .testBit _ _ _ _ _
    | exact .binary _ _ _ _ _

def findAccess (event : NodeFind.ARM64.Access) : AccessEvent where
  reads p := (∃ i, i < 4 ∧ p = event.pc + BitVec.ofNat 64 i) ∨
    ∃ a width, event.read = some (a, width) ∧ ∃ i < width, p = a + BitVec.ofNat 64 i
  writes p := ∃ a width, event.write = some (a, width) ∧ ∃ i < width, p = a + BitVec.ofNat 64 i
  releases _ := False
  changesProtection _ := False

private theorem paired_bytes (a p : Word) :
    ((∃ i, i < 8 ∧ p = a + BitVec.ofNat 64 i) ∨
      ∃ i, i < 8 ∧ p = a + 8#64 + BitVec.ofNat 64 i) ↔
      ∃ i, i < 16 ∧ p = a + BitVec.ofNat 64 i := by
  constructor
  · rintro (⟨i, lo, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨i, by omega, rfl⟩
    · exact ⟨8+i, by omega, by rw [BitVec.ofNat_add, ← BitVec.add_assoc]⟩
  · rintro ⟨i, fit, rfl⟩
    by_cases lo : i < 8
    · exact .inl ⟨i, lo, rfl⟩
    · exact .inr ⟨i-8, by omega, by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (i-8) = i by omega]⟩

theorem find_observed_access (s : State) (op : Instr)
    (valid : NodeAdd.ARM64.byteWordTraceInstruction op = true) :
    observedAccessEvent (instructionObservation op s) = findAccess (NodeFind.ARM64.observe s op) := by
  have supported := (Bool.and_eq_true_iff.mp valid).2
  have kind := (Bool.and_eq_true_iff.mp supported).1
  cases op <;> simp only [NodeAdd.ARM64.supportedKind, Bool.false_eq_true] at kind
  case' ldr w sz signed reg mode => cases w <;> cases sz <;> cases signed
  case' ldp w signed first second mode => cases w <;> cases signed
  case' stp w first second mode => cases w
  all_goals try { simp [NodeAdd.ARM64.byteWordTraceInstruction, NodeAdd.ARM64.supportedInstruction, NodeAdd.ARM64.supportedKind] at valid; done }
  all_goals unfold observedAccessEvent findAccess
  all_goals congr 1
  all_goals funext p
  all_goals
    simp [instructionObservation, NodeFind.ARM64.observe, Bucket.ARM64.observe,
      dataAccesses, MemWidth.bytes, paired_bytes]

theorem find_replay {base child ret : Word} {s t : State} {trace : List NodeFind.ARM64.Access}
    (actual : NodeAdd.ARM64.NodeFindClassified child ret s trace t) :
    ∃ events, Replay base s events t ∧ events.length = trace.length ∧
      events.map observedAccessEvent = trace.map findAccess ∧
      events.map InstructionObservation.pc = trace.map Bucket.ARM64.Access.pc := by
  induction actual with
  | done _ => exact ⟨[], .nil _, rfl, rfl, rfl⟩
  | @next before finish op trail live inside fetched valid tail ih =>
    obtain ⟨events, replay, count, observed, points⟩ := ih
    have source : (NodeFind.ARM64.program child).externAt? before.pc = none := by
      simp [NodeFind.ARM64.program, Program.ofWords, Program.externAt?, Program.hookAtOff?]
    have allowed : NodeFind.ARM64.hasLocalEffectsOnly op = true :=
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).2
    have moved := find_eval (base := base) (child := child) (s := before) allowed
    exact ⟨instructionObservation op before :: events,
      .retire (find_operation valid) live (fetch_from_unhooked source fetched) (moved.symm ▸ replay), by simp [count],
      by simp only [List.map_cons, find_observed_access _ _ valid, observed], by
        simp only [List.map_cons, points]
        congr 1
        change before.pc = _
        cases op <;> simp only [NodeFind.ARM64.observe, Bucket.ARM64.observe]
        all_goals try (repeat' split <;> rfl)
        case ldr w sz signed rt addr => cases w <;> cases sz <;> cases signed <;> rfl⟩

end Discv5.ChallengeNew.ARM64
