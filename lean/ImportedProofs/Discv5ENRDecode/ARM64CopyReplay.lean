import ImportedProofs.Discv5ENRDecode.ARM64ObservedReplay
import Requirements.Discv5CopyARM64

namespace Discv5.ENRDecode.ARM64

open Arm64
open Discv5.Copy.ARM64 (Observation Replay Completed observe instructions)

set_option maxRecDepth 16384

def copyBytes : Option (BitVec 64 × Nat) → List (BitVec 64)
  | none => []
  | some (addr, width) => (List.range width).map (fun i => addr + BitVec.ofNat 64 i)

def copyObservationAccesses (o : Observation) : Rlp.Baseline.Event :=
  { pc := o.pc, sp := 0, fetched := [], timingInputs := [],
    reads := copyBytes o.read, writes := copyBytes o.write }

private theorem copy_members {op : Instr} (inside : op ∈ instructions) :
    ReplayClass op ∧ ∀ s,
      (copyObservationAccesses (observe s op)).reads = (Rlp.ARM64.observation op s).reads ∧
      (copyObservationAccesses (observe s op)).writes = (Rlp.ARM64.observation op s).writes := by
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact ⟨.free rfl, fun _ => ⟨rfl, rfl⟩⟩
    | exact ⟨.load, fun _ => ⟨rfl, rfl⟩⟩
    | exact ⟨.store, fun _ => ⟨rfl, rfl⟩⟩

private theorem copy_eval (base : BitVec 64) (op : Instr) (s : State) :
    (Discv5.Copy.ARM64.program base).evalInst op s = replayExec op s := by
  change execInstWithSvc (evalSvc noSyscalls) op s = execInstWithSvc noSyscalls op s
  have same : evalSvc noSyscalls = noSyscalls := by
    funext state
    simp [evalSvc, noSyscalls, State.setStatus]
  rw [same]

private theorem copy_running {base ret : BitVec 64} {s out : State}
    {events : List Observation} (path : Replay base ret s events out)
    (finalLive : out.status = .Running) : s.status = .Running := by
  cases path <;> assumption

theorem replayCopyPath {base ret : BitVec 64} {before final : State}
    {trace : List Observation} (path : Replay base ret before trace final)
    (classes : ∀ event ∈ trace, event.instruction ∈ instructions)
    (finalLive : final.status = .Running) (paint : BitVec 64 → Bool) :
    ∀ (s : State) (known : BitVec 64 → Prop),
      before = s.setMem (eagerOn paint s.mem) →
      (∀ a, known a → s.mem.isLazyFree a = false) →
      ReplayReady paint known (trace.map copyObservationAccesses) →
      ∃ result, Replay base ret s trace result ∧
        final = result.setMem (eagerOn paint result.mem) ∧
        (∀ a, result.mem.perm a = s.mem.perm a) ∧
        ∀ a, replayWritten known (trace.map copyObservationAccesses) a → result.mem.isLazyFree a = false := by
  induction path with
  | done ghost =>
    intro s known initial clean _
    subst ghost
    exact ⟨s, .done s, rfl, fun _ => rfl, clean⟩
  | @next ghost final inst events running notReturned fetched tail ih =>
    intro s known initial clean ready
    subst ghost
    have recognized : (observe (s.setMem (eagerOn paint s.mem)) inst).instruction = inst := by
      unfold observe
      split <;> rfl
    have supported := copy_members (recognized ▸ classes _ List.mem_cons_self)
    have obs : observe (s.setMem (eagerOn paint s.mem)) inst = observe s inst := by
      unfold observe
      split <;> rfl
    simp only [List.map_cons, obs] at ready ⊢
    have reads : ReadBeforeStep s.mem paint inst s := by
      apply readBefore_of_observation
      intro a present painted
      exact clean a (ready.1 a ((supported.2 s).1.symm ▸ present) painted)
    have next := eagerOn_exec paint s inst supported.1 reads
    have live := copy_running tail finalLive
    rw [copy_eval, next] at live
    have nextClean : ∀ a, Written known (copyObservationAccesses (observe s inst)) a →
        (replayExec inst s).mem.isLazyFree a = false := by
      intro a available
      exact replayExec_eager_of_class s inst a supported.1 live
        (available.imp (clean a) (fun hit => (supported.2 s).2 ▸ hit))
    have eq : (Discv5.Copy.ARM64.program base).evalInst inst (s.setMem (eagerOn paint s.mem)) =
        (replayExec inst s).setMem (eagerOn paint (replayExec inst s).mem) :=
      (copy_eval _ _ _).trans next
    obtain ⟨out, rest, same, perm, eager⟩ := ih (fun e member => classes e (List.mem_cons_of_mem _ member))
      finalLive (replayExec inst s) _ eq nextClean ready.2
    have actualFetch : (Discv5.Copy.ARM64.program base).fetchMem s.mem s.pc = some inst := by
      change (Discv5.Copy.ARM64.program base).fetchMem (eagerOn paint s.mem) s.pc = some inst at fetched
      rwa [eagerOn_fetchMem] at fetched
    exact ⟨out, .next running notReturned actualFetch ((copy_eval _ _ _).symm ▸ rest), same,
      fun a => (perm a).trans (replayExec_perm s inst a supported.1 live), eager⟩

end Discv5.ENRDecode.ARM64
