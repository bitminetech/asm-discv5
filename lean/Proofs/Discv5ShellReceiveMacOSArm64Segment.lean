import Proofs.Discv5ShellReceiveMacOSArm64LocalPeer
import Models.Discv5ShellNowARM64SystemImages

namespace Discv5.ShellReceive.MacOS.ARM64
open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (observe Observation)

abbrev Slot := Fin Linked.words.length

def linkedProgram (base : Address) : Program := Program.ofWords base Linked.words [] noSyscalls

theorem fetch_linked {base : Address} {s : State} (loaded : Loaded Linked.words base s.mem)
    (i : Slot) (pc : s.pc = sitePC base i.val) :
    (linkedProgram base).fetchMem s.mem s.pc = decode Linked.words[i.val] := by
  obtain ⟨aligned, exec, word⟩ := loaded i
  have external : (linkedProgram base).externAt? (sitePC base i.val) = none := rfl
  rw [pc]
  simp only [Program.fetchMem, external, Option.isSome_none, Bool.false_eq_true, if_false,
    aligned, exec, Bool.not_true, word, ne_self_iff_false]

theorem image_after_peer {base : Address} {s : State} (loaded : Loaded Linked.words base s.mem)
    (a : Address) (b : BitVec 8) (outside : ∀ i : Slot, Apart a (sitePC base i.val) 4) :
    Loaded Linked.words base (patch s a b).mem := by
  intro i
  obtain ⟨align, execute, raw⟩ := loaded i
  obtain ⟨permit, bytes⟩ := patch_image_word (s := s) b (outside i)
  exact ⟨align, permit.trans execute, bytes.trans raw⟩

inductive Segment (base stop : Address) : State → List Observation → State → Prop where
  | done (state : State) : Segment base stop state [] state
  | step {s t : State} {remaining : List Observation} (i : Slot) {instruction : Instr}
      (running : s.status = .Running) (away : s.pc ≠ stop)
      (site : s.pc = sitePC base i.val)
      (decoded : decode Linked.words[i.val] = some instruction)
      (fetched : (linkedProgram base).fetchMem s.mem s.pc = some instruction)
      (suffix : Segment base stop ((linkedProgram base).evalInst instruction s) remaining t) :
      Segment base stop s (observe instruction s :: remaining) t

theorem linked_step {base stop : Address} {s : State} (image : Loaded Linked.words base s.mem)
    (running : s.status = .Running) (away : s.pc ≠ stop) (i : Slot)
    (site : s.pc = sitePC base i.val) {instruction : Instr}
    (decoded : decode Linked.words[i.val] = some instruction) :
    Segment base stop s [observe instruction s] ((linkedProgram base).evalInst instruction s) :=
  .step i running away site decoded ((fetch_linked image i site).trans decoded) (.done _)

theorem Segment.append {base stop : Address} {s t u : State} {front suffix : List Observation}
    (before : Segment base stop s front t) (after : Segment base stop t suffix u) :
    Segment base stop s (front ++ suffix) u := by
  induction before with
  | done => exact after
  | step slot running away site decoded fetched _ next =>
    exact .step slot running away site decoded fetched (next after)

def Independent (a : Address) (event : Observation) : Prop :=
  Apart a event.pc 4 ∧
    (∀ p n, event.read = some (p, n) → Apart a p n) ∧
    (∀ p n, event.write = some (p, n) → Apart a p n)

theorem Segment.commute {base stop a : Address} {b : BitVec 8} {s t : State} {trace : List Observation}
    (run : Segment base stop s trace t) (separate : ∀ event ∈ trace, Independent a event) :
    Segment base stop (patch s a b) trace (patch t a b) := by
  induction run with
  | done s => exact .done _
  | @step s t remaining i instruction running away site decoded fetched suffix ih =>
    have checked := separate (observe instruction s) (List.mem_cons_self ..)
    have independent : Apart a s.pc 4 := by
      rw [← observe_pc instruction s]
      exact checked.1
    have patchedFetch := (patch_fetch (linkedProgram base) s a b independent).trans fetched
    obtain ⟨state, event⟩ := linked_retirement_commutes (linkedProgram base) s a b
      (List.getElem_mem i.isLt) decoded checked.2.1 checked.2.2
    have tail := ih (fun obs member => separate obs (List.mem_cons_of_mem _ member))
    rw [← state] at tail
    rw [← event]
    exact .step i running away site decoded patchedFetch tail

end Discv5.ShellReceive.MacOS.ARM64
