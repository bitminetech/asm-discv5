import Proofs.Discv5NodeAddARM64
import Models.Discv5NodeAddARM64Boundary
import Proofs.Discv5BucketARM64Frame

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in)

theorem Replay.append {base stop : Address} {s u t : State} {a b : List Event}
    (first : Replay base stop s a u) (rest : Replay base stop u b t) :
    Replay base stop s (a++b) t := by
  induction first with
  | done => exact rest
  | next i live inside pc fetched _ ih => exact .next i live inside pc fetched (ih rest)
  | child i bound pc link ready native _ ih =>
    rw [List.append_assoc]
    exact .child i bound pc link ready native (ih rest)

theorem caller_inside {initial : State} (entry : Entry initial enr) (i : Site) :
    (callerCode initial).Contains (sitePC initial.pc i) :=
  offset_in (entry.textValid _ (by simp [codeRegions]))
    (by change 4*i.val<444; have := i.isLt; omega)

theorem retire {initial s t : State} (entry : Entry initial enr) (i : Site)
    (image : ImageLoaded initial.pc s.mem) (live : s.status = .Running) (pc : s.pc = sitePC initial.pc i)
    (effect : (program initial.pc).evalInst instructions[i.val]! s = t) :
    Replay initial.pc (continuation initial) s [.caller (observe s instructions[i.val]!)] t := by
  have inside : s.pc ≠ continuation initial := by
    intro eq
    apply entry.returnOutside (callerCode initial) (by simp [codeRegions])
    rw [← eq,pc]
    exact caller_inside entry i
  rw [← effect]
  exact .next i live inside pc (by rw [pc]; exact fetch_image image i) (.done _)

theorem child_terminates (checked : CheckedChildren) (kind : Child) {s : State} (entry : ChildEntry s kind) :
    ∃ (t : State) (trace : List (Observation kind)), ChildCompleted s t kind trace := by
  cases kind
  · obtain ⟨t,trace,run,_⟩ := checked.endpoint.termination s entry
    exact ⟨t,trace,run⟩
  · obtain ⟨⟨t,trace,run,_⟩,_⟩ := checked.equal.termination s entry
    exact ⟨t,trace,run⟩
  · obtain ⟨t,trace,run,_⟩ := checked.find.termination s entry
    exact ⟨t,trace,run⟩
  · obtain ⟨t,trace,run,_⟩ := checked.fits.termination s entry
    exact ⟨t,trace,run⟩
  · obtain ⟨t,trace,run,_⟩ := checked.bucket.termination s entry
    exact ⟨t,trace,run⟩
  · obtain ⟨⟨t,trace,run,_⟩,_⟩ := checked.count.termination s entry
    exact ⟨t,trace,run⟩
  · obtain ⟨t,trace,run,_⟩ := checked.zero.termination s entry
    exact ⟨t,trace,run⟩
  · obtain ⟨t,trace,run,_⟩ := checked.copy.termination s entry
    exact ⟨t,trace,run⟩

theorem invoke_child {initial s : State} (checked : CheckedChildren) (i : Site) {kind : Child}
    (bound : childAt i = some kind) (pc : s.pc = childPC initial.pc kind)
    (link : s.readReg64 .lr = sitePC initial.pc i+4#64) (entry : ChildEntry s kind) :
    ∃ (t : State) (trace : List (Observation kind)),
      Replay initial.pc (continuation initial) s (trace.map (Event.child kind)) t ∧
      ChildCompleted s t kind trace := by
  obtain ⟨t,events,done⟩ := child_terminates checked kind entry
  refine ⟨t,events,?_,done⟩
  have actual := Replay.child (base:=initial.pc) (stop:=continuation initial) i bound pc link entry done (.done t)
  simpa only [List.append_nil] using actual

end Discv5.NodeAdd.ARM64
