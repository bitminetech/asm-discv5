import Proofs.Discv5NodeAddARM64Run
import Proofs.Discv5ByteEqualARM64Replay
import Proofs.Discv5NodeFindARM64Run
import Proofs.Discv5BucketARM64Replay

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- The node-count callee's fetched execution has a unique first return. -/
theorem count_replay_unique {base stop : Address} {s a b : State}
    {xs ys : List Discv5.Model.NodeCount.ARM64.Observation}
    (outside : ∀ site : Fin 29, stop ≠ Discv5.Model.NodeCount.ARM64.sitePC base site)
    (first : Discv5.Model.NodeCount.ARM64.Replay base s xs a) (ar : a.pc = stop)
    (second : Discv5.Model.NodeCount.ARM64.Replay base s ys b) (br : b.pc = stop) :
    a = b ∧ xs = ys := by
  induction first generalizing b ys with
  | done =>
    cases second with
    | done => exact ⟨rfl,rfl⟩
    | next site here => exact (outside site (ar.symm.trans here)).elim
  | @next current final trace site here live fetch rest ih =>
    cases second with
    | done => exact (outside site (br.symm.trans here)).elim
    | next other otherHere otherLive otherFetch otherRest =>
      have same := Option.some.inj (fetch.symm.trans otherFetch)
      have step : (Discv5.Model.NodeCount.ARM64.program base).evalInst
          Discv5.Model.NodeCount.ARM64.instructions[site.val]! current =
          (Discv5.Model.NodeCount.ARM64.program base).evalInst
          Discv5.Model.NodeCount.ARM64.instructions[other.val]! current := by rw [same]
      obtain ⟨stateEq,traceEq⟩ := ih ar (step.symm ▸ otherRest) br
      exact ⟨stateEq,by rw [same,traceEq]⟩

/-- Each of the eight linked callee contracts has a unique completed
execution and observation list from a ready entry. -/
theorem child_completed_unique (checked : CheckedChildren) (kind : Child)
    {s a b : State} {xs ys : List (Observation kind)}
    (entry : ChildEntry s kind) (first : ChildCompleted s a kind xs)
    (second : ChildCompleted s b kind ys) : a = b ∧ xs = ys := by
  cases kind with
  | endpoint =>
    obtain ⟨t,trace,_,_,_,unique,_⟩ := checked.endpoint.termination s entry
    obtain ⟨ha,hx⟩ := unique a xs first
    obtain ⟨hb,hy⟩ := unique b ys second
    exact ⟨ha.trans hb.symm,hx.trans hy.symm⟩
  | equal =>
    obtain ⟨trace,state⟩ := first.1.completed_unique entry.returnOutside first.2 second.1 second.2
    exact ⟨state,trace⟩
  | find => exact first.1.unique second.1 first.2.1 second.2.1
  | fits =>
    obtain ⟨t,trace,_,_,_,unique⟩ := checked.fits.termination s entry
    obtain ⟨ha,hx⟩ := unique a xs first
    obtain ⟨hb,hy⟩ := unique b ys second
    exact ⟨ha.trans hb.symm,hx.trans hy.symm⟩
  | bucket => exact first.1.unique second.1 first.2 second.2
  | count => exact count_replay_unique entry.returnOutside first.1 first.2 second.1 second.2
  | zero =>
    obtain ⟨t,trace,_,_,_,unique⟩ := checked.zero.termination s entry
    obtain ⟨ha,hx⟩ := unique a xs first
    obtain ⟨hb,hy⟩ := unique b ys second
    exact ⟨ha.trans hb.symm,hx.trans hy.symm⟩
  | copy =>
    obtain ⟨t,trace,_,_,_,_,unique,_⟩ := checked.copy.termination s entry
    obtain ⟨ha,hx⟩ := unique a xs first
    obtain ⟨hb,hy⟩ := unique b ys second
    exact ⟨ha.trans hb.symm,hx.trans hy.symm⟩

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in)

/-- Linked child entries cannot also be wrapper instruction sites. -/
theorem child_not_caller {s : State} (entry : Entry s enr) (kind : Child) (i : Site) :
    childPC s.pc kind ≠ sitePC s.pc i := by
  intro same
  apply child_before_wrapper entry kind i
  rw [← same]
  have member : childCode s kind ∈ codeRegions s := by
    cases kind <;> simp [codeRegions]
  have valid := entry.textValid _ member
  have positive : 0 < (childCode s kind).size := by
    change 0 < childExtent kind
    cases kind <;> decide
  have hit := offset_in valid positive
  simpa [childCode] using hit

/-- The 111 instruction addresses remain distinct under the valid code extent. -/
theorem sitePC_injective {s : State} (entry : Entry s enr) {i j : Site}
    (same : sitePC s.pc i = sitePC s.pc j) : i = j := by
  have extent := entry.textValid (callerCode s) (by simp [codeRegions])
  change s.pc.toNat+444≤2^64 at extent
  have hi := i.isLt
  have hj := j.isLt
  have nat := congrArg BitVec.toNat same
  unfold sitePC at nat
  rw [BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 4*i.val<2^64),
    Nat.mod_eq_of_lt (by omega : 4*j.val<2^64),
    Nat.mod_eq_of_lt (by omega : s.pc.toNat+4*i.val<2^64),
    Nat.mod_eq_of_lt (by omega : s.pc.toNat+4*j.val<2^64)] at nat
  apply Fin.ext
  omega

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in)

theorem child_not_return {s : State} (entry : Entry s enr) (kind : Child) :
    childPC s.pc kind ≠ continuation s := by
  intro same
  apply entry.returnOutside (childCode s kind) (by cases kind <;> simp [codeRegions])
  rw [← same]
  have valid := entry.textValid (childCode s kind) (by cases kind <;> simp [codeRegions])
  have positive : 0 < (childCode s kind).size := by
    change 0 < childExtent kind
    cases kind <;> decide
  simpa [childCode] using offset_in valid positive

/-- Every finite wrapper replay is a prefix of a completed replay. Child
calls are atomic here; each child supplies its own fetched execution. -/
theorem Replay.prefix {initial s t u : State} {events head : List Event}
    (entry : Entry initial enr) (checked : CheckedChildren)
    (complete : Replay initial.pc (continuation initial) s events t)
    (returned : t.pc = continuation initial)
    (partialRun : Replay initial.pc (continuation initial) s head u) :
    ∃ tail, events = head ++ tail ∧ Replay initial.pc (continuation initial) u tail t := by
  induction complete generalizing u head with
  | done =>
    cases partialRun with
    | done => exact ⟨[],rfl,.done _⟩
    | next _ _ inside _ _ _ => exact (inside returned).elim
    | child _ _ pc _ _ _ _ => exact (child_not_return entry _ (pc.symm.trans returned)).elim
  | @next current final events i live inside pc fetch rest ih =>
    cases partialRun with
    | done => exact ⟨_,rfl,.next i live inside pc fetch rest⟩
    | next j _ _ pc' fetch' rest' =>
      have same := Option.some.inj (fetch.symm.trans fetch')
      have step : (program initial.pc).evalInst instructions[i.val]! current =
          (program initial.pc).evalInst instructions[j.val]! current := by rw [same]
      obtain ⟨tail,eq,finish⟩ := ih returned (step.symm ▸ rest')
      exact ⟨tail,by simpa only [same,List.cons_append] using congrArg (List.cons (Event.caller (observe current instructions[j.val]!))) eq,finish⟩
    | child j bound pc' link ready native tail =>
      exact (child_not_caller entry _ i (pc'.symm.trans pc)).elim
  | @child current middle final events kind observed i bound pc link ready native rest ih =>
    cases partialRun with
    | done => exact ⟨_,by simp, .child i bound pc link ready native rest⟩
    | next j _ _ pc' _ _ => exact (child_not_caller entry kind j (pc.symm.trans pc')).elim
    | @child _ other _ otherEvents otherKind otherTrace j bound' pc' link' ready' native' rest' =>
      have addr : sitePC initial.pc i = sitePC initial.pc j := by
        have h := congrArg (fun x : Address => x - 4#64) (link.symm.trans link')
        simpa using h
      have site : i = j := sitePC_injective entry addr
      subst j
      have typeEq : kind = otherKind := Option.some.inj (bound.symm.trans bound')
      subst otherKind
      obtain ⟨stateEq,traceEq⟩ := child_completed_unique checked kind ready native native'
      subst other
      subst otherTrace
      obtain ⟨tail,eq,finish⟩ := ih returned rest'
      exact ⟨tail,by simp only [eq,List.append_assoc],finish⟩

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem Replay.unique {s a b : State} {xs ys : List Event}
    (entry : Entry s enr) (checked : CheckedChildren)
    (first : Replay s.pc (continuation s) s xs a) (ar : a.pc = continuation s)
    (second : Replay s.pc (continuation s) s ys b) (br : b.pc = continuation s) :
    a = b ∧ xs = ys := by
  obtain ⟨tail,eq,suffix⟩ := first.prefix entry checked ar second
  cases suffix with
  | done => exact ⟨rfl,by simpa using eq⟩
  | next _ _ inside _ _ _ => exact (inside br).elim
  | child _ _ pc _ _ _ _ => exact (child_not_return entry _ (pc.symm.trans br)).elim

/-- Every completed wrapper execution is the execution that materializes
the reference decision, and every allowed wrapper prefix can be extended. -/
theorem complete_and_progress {s : State} (entry : Entry s enr) (children : CheckedChildren) :
    (∀ t events, Completed s t events → Executed s t enr events) ∧
    (∀ mid head, Replay s.pc (continuation s) s head mid →
      ∃ t tail, Replay s.pc (continuation s) mid tail t ∧ Completed s t (head ++ tail)) := by
  obtain ⟨expected,trace,run⟩ := execute entry children
  constructor
  · intro t events completed
    obtain ⟨rfl,rfl⟩ := Replay.unique entry children run.completed.1 run.completed.2.1 completed.1 completed.2.1
    exact run
  · intro mid head prefixRun
    obtain ⟨tail,eq,suffix⟩ := run.completed.1.prefix entry children run.completed.2.1 prefixRun
    refine ⟨expected,tail,suffix,?_,run.completed.2⟩
    rw [← eq]
    exact run.completed.1

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- The final memory frame holds for every completed wrapper execution. -/
theorem completed_memory_frame {s t : State} {events : List Event}
    (entry : Entry s enr) (children : CheckedChildren) (complete : Completed s t events) :
    (∀ a, ¬(stack s).Contains a → ¬(tableLoan s).Contains a →
      ¬(refreshLoan s).Contains a → t.mem.cells a = s.mem.cells a) ∧
    (∀ a, t.mem.perm a = s.mem.perm a) :=
  ((complete_and_progress entry children).1 t events complete).memory_frame entry

theorem completed_read_only {s t : State} {events : List Event}
    (entry : Entry s enr) (children : CheckedChildren) (complete : Completed s t events)
    (readonly : reference (view s) (decodedRecord s enr) = .omit ∨
      ∃ i, reference (view s) (decodedRecord s enr) = .retain i) :
    (∀ a, ¬(stack s).Contains a → t.mem.cells a = s.mem.cells a) ∧
      ∀ a, t.mem.perm a = s.mem.perm a :=
  ((complete_and_progress entry children).1 t events complete).read_only readonly

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- A rejected or retained node leaves the state header and all table slots
byte-for-byte unchanged. -/
theorem completed_read_only_state {s t : State} {events : List Event}
    (entry : Entry s enr) (children : CheckedChildren) (complete : Completed s t events)
    (readonly : reference (view s) (decodedRecord s enr) = .omit ∨
      ∃ i, reference (view s) (decodedRecord s enr) = .retain i) :
    (∀ a, (stateHeader s).Contains a → t.mem.cells a = s.mem.cells a) ∧
    (∀ a, (tableLoan s).Contains a → t.mem.cells a = s.mem.cells a) := by
  have frame := (completed_read_only entry children complete readonly).1
  constructor
  · intro a inside
    apply frame a
    intro overlap
    exact entry.stackSeparate (stateHeader s) (by simp [readRegions]) (prefix_not_stack s) a overlap inside
  · intro a inside
    apply frame a
    intro overlap
    exact entry.stackSeparate (tableLoan s) (by simp [readRegions]) (table_not_stack s) a overlap inside

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- The ordinary inputs retain their bytes through every completed call. -/
theorem completed_input_frame {s t : State} {events : List Event}
    (entry : Entry s enr) (children : CheckedChildren) (complete : Completed s t events)
    (r : Region) (input : r ∈ [scratch s,enrInput s,recordHeader s,recordPayload s]) :
    ∀ a, r.Contains a → t.mem.cells a = s.mem.cells a := by
  have readable : r ∈ readRegions s := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at input
    rcases input with rfl | rfl | rfl | rfl <;> simp [readRegions]
  have portable : r ∈ [scratch s,enrInput s,recordHeader s,recordPayload s,stack s] ++ codeRegions s := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at input
    rcases input with rfl | rfl | rfl | rfl <;> simp
  have distinct : r ≠ stack s := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at input
    rcases input with rfl | rfl | rfl | rfl
    · exact scratch_not_stack s
    · exact enr_not_stack s
    · exact header_not_stack s
    · exact payload_not_stack entry
  intro a inside
  apply (completed_memory_frame entry children complete).1 a
  · intro overlap
    exact entry.stackSeparate r (List.mem_append_left _ readable) distinct a overlap inside
  · intro overlap
    exact entry.portableSeparate (tableLoan s) (by simp) r portable a overlap inside
  · intro overlap
    exact entry.portableSeparate (refreshLoan s) (by simp) r portable a overlap inside

end Discv5.NodeAdd.ARM64
