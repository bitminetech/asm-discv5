import ImportedProofs.Discv5ChallengeNew.ARM64.Native
import Proofs.Discv5NodeAddARM64LoanRetire

namespace Discv5.ChallengeNew.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)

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

theorem copy_replay {base child ret : Word} {s t : State} {trace : List Copy.ARM64.Observation}
    (actual : Copy.ARM64.Replay child ret s trace t)
    (ops : ∀ e ∈ trace, e.instruction ∈ Copy.ARM64.instructions) :
    ∃ events, Replay base s events t ∧ events.length = trace.length := by
  induction actual with
  | done _ => exact ⟨[], .nil _, rfl⟩
  | @next u finish op trail live away fetched tail ih =>
    obtain ⟨events, replay, count⟩ := ih (fun e seen => ops e (List.mem_cons_of_mem _ seen))
    have source : (Copy.ARM64.program child).externAt? u.pc = none := by
      simp [Copy.ARM64.program, Program.ofWords, Program.externAt?, Program.hookAtOff?]
    have moved : (program base).evalInst op u = (Copy.ARM64.program child).evalInst op u := rfl
    have member := ops _ List.mem_cons_self
    rw [copy_observed_opcode] at member
    exact ⟨instructionObservation op u :: events,
      .retire (copy_operation member) live (fetch_from_unhooked source fetched) (moved.symm ▸ replay), by simp [count]⟩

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

theorem store_replay {base child : Word} {s t : State} {count : Nat}
    {trace : List StoreBE.ARM64.Observation}
    (actual : StoreBE.ARM64.Retires (StoreBE.ARM64.program child) count trace s t)
    (allowed : ∀ e ∈ trace, e.leaf = true) :
    ∃ events, Replay base s events t ∧ events.length = count := by
  induction actual with
  | refl _ => exact ⟨[], .nil _, rfl⟩
  | @step before after finish n trail current next ih =>
    have source (p : Word) : (StoreBE.ARM64.program child).externAt? p = none := by
      simp [StoreBE.ARM64.program, Program.ofWords, Program.externAt?, Program.hookAtOff?]
    obtain ⟨events, replay, count⟩ := ih fun e seen => allowed e (List.mem_cons_of_mem _ seen)
    cases current with
    | exec live fetch =>
      have adm := fetch_from_unhooked (base := base) (source before.pc) fetch
      have head := allowed _ List.mem_cons_self
      simp [StoreBE.ARM64.observation, fetch] at head
      exact ⟨_, .retire (store_operation head) live adm replay, by simp [count]⟩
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

theorem find_replay {base child ret : Word} {s t : State} {trace : List NodeFind.ARM64.Access}
    (actual : NodeAdd.ARM64.NodeFindClassified child ret s trace t) :
    ∃ events, Replay base s events t ∧ events.length = trace.length := by
  induction actual with
  | done _ => exact ⟨[], .nil _, rfl⟩
  | @next before finish op trail live inside fetched valid tail ih =>
    obtain ⟨events, replay, count⟩ := ih
    have source : (NodeFind.ARM64.program child).externAt? before.pc = none := by
      simp [NodeFind.ARM64.program, Program.ofWords, Program.externAt?, Program.hookAtOff?]
    have allowed : NodeFind.ARM64.hasLocalEffectsOnly op = true :=
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).2
    have moved := find_eval (base := base) (child := child) (s := before) allowed
    exact ⟨instructionObservation op before :: events,
      .retire (find_operation valid) live (fetch_from_unhooked source fetched) (moved.symm ▸ replay), by simp [count]⟩

end Discv5.ChallengeNew.ARM64
