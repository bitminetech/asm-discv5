import Models.Discv5NodeAddARM64Contract
import Proofs.Discv5NodeAddARM64Readback

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- Two hook-equivalent programs with the same supervisor handler execute
identical memory-fetched instructions, regardless of their image metadata. -/
theorem native_step_transfer {p q : Program} {s t : State}
    (hooks : ∀ pc, p.externAt? pc = q.externAt? pc) (svc : p.svc = q.svc)
    (step : Step p s t) : Step q s t := by
  have fetch (m : Memory) (pc : Address) : p.fetchMem m pc = q.fetchMem m pc := by
    simp only [Program.fetchMem, hooks]
  cases step with
  | exec running instruction =>
    have h : Step q _ (q.evalInst _ _) := .exec running ((fetch _ _).symm.trans instruction)
    simpa only [Program.evalInst, svc] using h
  | halt_unmapped running unmapped external =>
    exact .halt_unmapped running ((fetch _ _).symm.trans unmapped) ((hooks _).symm.trans external)
  | extern running external keep symtab =>
    exact .extern running ((hooks _).symm.trans external) keep symtab
  | extern_fault running external failed =>
    exact .extern_fault running ((hooks _).symm.trans external) failed

theorem until_steps {p : Program} {stop : State → Prop} {s t : State}
    (run : StepsUntil p stop s t) : Steps p s t := by
  induction run with
  | refl => exact .refl _
  | step _ h _ ih => exact .step h ih

theorem steps_transfer {p q : Program} {s t : State}
    (hooks : ∀ pc, p.externAt? pc = q.externAt? pc) (svc : p.svc = q.svc)
    (run : Steps p s t) : Steps q s t := by
  induction run with
  | refl => exact .refl _
  | step h _ ih => exact .step (native_step_transfer hooks svc h) ih

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem copy_instruction_handler (base child : Address) (i : Instr)
    (inImage : i ∈ Discv5.Copy.ARM64.instructions) (s : State) :
    (Discv5.Copy.ARM64.program child).evalInst i s = (program base).evalInst i s := by
  simp only [Discv5.Copy.ARM64.instructions, List.mem_cons, List.not_mem_nil, or_false] at inImage
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem copy_replay_native {base child stop : Address} {s t : State}
    {events : List Discv5.Copy.ARM64.Observation}
    (run : Discv5.Copy.ARM64.Replay child stop s events t)
    (image : ∀ event ∈ events, event.instruction ∈ Discv5.Copy.ARM64.instructions) :
    Steps (program base) s t := by
  induction run with
  | done => exact .refl _
  | @next s final i trace running inside fetched tail ih =>
    have valid : i ∈ Discv5.Copy.ARM64.instructions := by
      have h := image (Discv5.Copy.ARM64.observe s i) (by simp)
      simp only [Discv5.Copy.ARM64.observe] at h
      repeat' split at h <;> simp_all
    have fetch : (program base).fetchMem s.mem s.pc = some i := by
      simpa [program, Discv5.Copy.ARM64.program, Program.fetchMem, Program.externAt?,
        Program.hookAtOff?, Program.ofWords] using fetched
    have head : Step (program base) s ((Discv5.Copy.ARM64.program child).evalInst i s) := by
      rw [copy_instruction_handler base child i valid]
      exact .exec running fetch
    apply Steps.step head
    apply ih
    intro event member
    exact image event (by simp [member])

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem zero_instruction_handler (base child : Address) (i : Instr)
    (inImage : i ∈ Discv5.Zero.ARM64.instructions) (s : State) :
    (Discv5.Zero.ARM64.program child).evalInst i s = (program base).evalInst i s := by
  simp only [Discv5.Zero.ARM64.instructions, List.mem_cons, List.not_mem_nil, or_false] at inImage
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem zero_replay_native {base child stop : Address} {s t : State}
    {events : List Discv5.Zero.ARM64.Observation}
    (run : Discv5.Zero.ARM64.Replay child stop s events t)
    (image : ∀ event ∈ events, event.instruction ∈ Discv5.Zero.ARM64.instructions) :
    Steps (program base) s t := by
  induction run with
  | done => exact .refl _
  | @next s final i trace running inside fetched tail ih =>
    have valid : i ∈ Discv5.Zero.ARM64.instructions := by
      have h := image (Discv5.Zero.ARM64.observe s i) (by simp)
      simp only [Discv5.Zero.ARM64.observe] at h
      repeat' split at h <;> simp_all
    have fetch : (program base).fetchMem s.mem s.pc = some i := by
      simpa [program, Discv5.Zero.ARM64.program, Program.fetchMem, Program.externAt?,
        Program.hookAtOff?, Program.ofWords] using fetched
    have head : Step (program base) s ((Discv5.Zero.ARM64.program child).evalInst i s) := by
      rw [zero_instruction_handler base child i valid]
      exact .exec running fetch
    apply Steps.step head
    apply ih
    intro event member
    exact image event (by simp [member])


end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem endpoint_instruction_handler (base child : Address) (i : Instr)
    (inImage : i ∈ Discv5.ENREndpoint.ARM64.instructions) (s : State) :
    (Discv5.ENREndpoint.ARM64.program child).evalInst i s = (program base).evalInst i s := by
  simp only [Discv5.ENREndpoint.ARM64.instructions, List.mem_cons, List.not_mem_nil, or_false] at inImage
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem endpoint_replay_native {base child stop : Address} {s t : State}
    {events : List Discv5.ENREndpoint.ARM64.Observation}
    (run : Discv5.ENREndpoint.ARM64.Replay child stop s events t)
    (image : ∀ event ∈ events, event.instruction ∈ Discv5.ENREndpoint.ARM64.instructions) :
    Steps (program base) s t := by
  induction run with
  | done => exact .refl _
  | @next s final i trace running inside fetched tail ih =>
    have valid : i ∈ Discv5.ENREndpoint.ARM64.instructions := by
      have h := image (Discv5.ENREndpoint.ARM64.observe s i) (by simp)
      simp only [Discv5.ENREndpoint.ARM64.observe] at h
      repeat' split at h <;> simp_all
    have fetch : (program base).fetchMem s.mem s.pc = some i := by
      simpa [program, Discv5.ENREndpoint.ARM64.program, Program.fetchMem, Program.externAt?,
        Program.hookAtOff?, Program.ofWords] using fetched
    have head : Step (program base) s ((Discv5.ENREndpoint.ARM64.program child).evalInst i s) := by
      rw [endpoint_instruction_handler base child i valid]
      exact .exec running fetch
    apply Steps.step head
    apply ih
    intro event member
    exact image event (by simp [member])


end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem count_replay_steps {base : Address} {s t : State}
    {events : List Discv5.Model.NodeCount.ARM64.Observation}
    (run : Discv5.Model.NodeCount.ARM64.Replay base s events t) :
    Steps (Discv5.Model.NodeCount.ARM64.program base) s t := by
  induction run with
  | done => exact .refl _
  | next _ _ running fetch _ ih => exact .step (.exec running fetch) ih

theorem fits_native_steps {base stop : Address} {s t : State} {events : List Discv5.IPFits.ARM64.Access}
    (run : Discv5.IPFits.ARM64.NativeReplay base stop s events t) :
    Steps (Discv5.IPFits.ARM64.program base) s t := by
  induction run with
  | done => exact .refl _
  | next live _ fetch _ ih => exact .step (.exec live fetch) ih

theorem count_handler (base child : Address) (site : Fin 29) (s : State) :
    (Discv5.Model.NodeCount.ARM64.program child).evalInst Discv5.Model.NodeCount.ARM64.instructions[site.val]! s =
      (program base).evalInst Discv5.Model.NodeCount.ARM64.instructions[site.val]! s := by
  obtain ⟨i, bound⟩ := site
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 := by omega
  rcases choices with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25 | h26 | h27 | h28 <;> subst i <;> rfl

theorem equal_handler (base child : Address) (site : Fin 11) (s : State) :
    (Discv5.Model.ByteEqual.ARM64.program child).evalInst Discv5.Model.ByteEqual.ARM64.instructions[site.val]! s =
      (program base).evalInst Discv5.Model.ByteEqual.ARM64.instructions[site.val]! s := by
  obtain ⟨i, bound⟩ := site
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
  rcases choices with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 <;> subst i <;> rfl

theorem equal_replay_native {base child : Address} {s t : State}
    {events : List Discv5.Model.ByteEqual.ARM64.Observation}
    (run : Discv5.Model.ByteEqual.ARM64.Replay child s events t) : Steps (program base) s t := by
  induction run with
  | done => exact .refl _
  | @next current final tail site here live fetch rest ih =>
    have fetch' : (program base).fetchMem current.mem current.pc = some Discv5.Model.ByteEqual.ARM64.instructions[site.val]! := by
      simpa [program, Discv5.Model.ByteEqual.ARM64.program, Program.fetchMem, Program.externAt?,
        Program.hookAtOff?, Program.ofWords] using fetch
    have head : Step (program base) current ((Discv5.Model.ByteEqual.ARM64.program child).evalInst
        Discv5.Model.ByteEqual.ARM64.instructions[site.val]! current) := by
      rw [equal_handler base child site]
      exact .exec live fetch'
    exact .step head ih

theorem count_replay_native {base child : Address} {s t : State}
    {events : List Discv5.Model.NodeCount.ARM64.Observation}
    (run : Discv5.Model.NodeCount.ARM64.Replay child s events t) : Steps (program base) s t := by
  induction run with
  | done => exact .refl _
  | @next current final tail site here live fetch rest ih =>
    have fetch' : (program base).fetchMem current.mem current.pc = some Discv5.Model.NodeCount.ARM64.instructions[site.val]! := by
      simpa [program, Discv5.Model.NodeCount.ARM64.program, Program.fetchMem, Program.externAt?,
        Program.hookAtOff?, Program.ofWords] using fetch
    have head : Step (program base) current ((Discv5.Model.NodeCount.ARM64.program child).evalInst
        Discv5.Model.NodeCount.ARM64.instructions[site.val]! current) := by
      rw [count_handler base child site]
      exact .exec live fetch'
    exact .step head ih

theorem child_steps {base : Address} {s t : State} {kind : Child}
    {events : List (Observation kind)} (children : CheckedChildren)
    (ready : ChildEntry s kind) (completed : ChildCompleted s t kind events) :
    Steps (program base) s t := by
  cases kind with
  | endpoint =>
    exact endpoint_replay_native completed.1 ((children.endpoint.effects s t events ready completed).2)
  | zero =>
    exact zero_replay_native completed.1 ((children.zero.effects s t events ready completed).2)
  | copy =>
    exact copy_replay_native completed.1 ((children.copy.effects s t events ready completed).2)
  | find =>
    apply steps_transfer (q:=program base) (p:=Discv5.NodeFind.ARM64.program s.pc) (fun _ => rfl) rfl
    exact until_steps completed.1.native
  | fits =>
    apply steps_transfer (q:=program base) (p:=Discv5.IPFits.ARM64.program s.pc) (fun _ => rfl) rfl
    exact fits_native_steps completed.1
  | bucket =>
    apply steps_transfer (q:=program base) (p:=Discv5.Bucket.ARM64.program s.pc) (fun _ => rfl) rfl
    exact until_steps completed.1.firstReturn
  | equal => exact equal_replay_native completed.1
  | count => exact count_replay_native completed.1

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem append_steps {p : Program} {s u t : State} (head : Steps p s u) (tail : Steps p u t) : Steps p s t := by
  induction head with
  | refl => exact tail
  | step h _ ih => exact .step h (ih tail)

/-- Expand every call node of the checked wrapper replay into the real
memory-fetched ARM instruction semantics, including nested leaf calls. -/
theorem Replay.nativeSteps {base stop : Address} {s t : State} {events : List Event}
    (children : CheckedChildren) (run : Replay base stop s events t) : Steps (program base) s t := by
  induction run with
  | done => exact .refl _
  | next _ live _ _ fetched _ ih => exact .step (.exec live fetched) ih
  | child _ _ _ _ ready native _ ih => exact append_steps (child_steps children ready native) ih

theorem completed_native_steps {s t : State} {events : List Event}
    (children : CheckedChildren) (run : Completed s t events) :
    Steps (program s.pc) s t := run.1.nativeSteps children

theorem exists_native_return {s : State} (entry : Entry s enr) (children : CheckedChildren) :
    ∃ t, Steps (program s.pc) s t ∧ t.pc = continuation s ∧ t.status = .Running := by
  obtain ⟨t,events,executed⟩ := execute entry children
  exact ⟨t,completed_native_steps children executed.completed,executed.completed.2⟩

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem step_live {p : Program} {s t : State} (step : Step p s t) : s.status = .Running := by
  cases step <;> assumption

theorem first_return_of_steps {p : Program} {stop : Address} {s t : State}
    (run : Steps p s t) (returned : t.pc = stop) (live : t.status = .Running) :
    ∃ u, StepsUntil p (fun st => st.pc = stop) s u ∧ u.pc = stop ∧ u.status = .Running := by
  induction run with
  | refl => exact ⟨_,.refl _,returned,live⟩
  | @step a b c head tail ih =>
    by_cases atStop : a.pc = stop
    · exact ⟨a,.refl _,atStop,step_live head⟩
    · obtain ⟨u,rest,pc,running⟩ := ih returned live
      exact ⟨u,.step atStop head rest,pc,running⟩

theorem step_unique (base : Address) {s a b : State}
    (left : Step (program base) s a) (right : Step (program base) s b) : a=b := by
  cases left <;> cases right <;>
    simp_all [program, Program.externAt?, Program.hookAtOff?, Program.ofWords]

theorem native_prefix_extends {base stop : Address} {s u t : State}
    (finished : StepsUntil (program base) (fun st => st.pc = stop) s t)
    (atStop : t.pc = stop)
    (segment : StepsUntil (program base) (fun st => st.pc = stop) s u) :
    StepsUntil (program base) (fun st => st.pc = stop) u t := by
  induction finished generalizing u with
  | refl =>
    cases segment with
    | refl => exact .refl _
    | step inside => exact (inside atStop).elim
  | step inside first rest ih =>
    cases segment with
    | refl => exact .step inside first rest
    | step _ second more =>
      cases step_unique base first second
      exact ih atStop more

theorem native_progress {s : State} (entry : Entry s enr) (children : CheckedChildren) :
    ∃ t, t.pc = continuation s ∧ t.status = .Running ∧
      ∀ u, StepsUntil (program s.pc) (fun st => st.pc = continuation s) s u →
        StepsUntil (program s.pc) (fun st => st.pc = continuation s) u t := by
  obtain ⟨t,run,pc,live⟩ := exists_native_return entry children
  obtain ⟨first,run,pc,live⟩ := first_return_of_steps run pc live
  exact ⟨first,pc,live,fun _ segment => native_prefix_extends run pc segment⟩

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem until_starts_live {p : Program} {stop : State → Prop} {s t : State}
    (run : StepsUntil p stop s t) (live : t.status = .Running) : s.status = .Running := by
  cases run with
  | refl => exact live
  | step _ head => exact step_live head

/-- Every non-returned native prefix has a real decoded next instruction;
unmapped fetches, hooks and halted states cannot occur along that prefix. -/
theorem native_prefix_next {s u : State} (entry : Entry s enr) (children : CheckedChildren)
    (run : StepsUntil (program s.pc) (fun st => st.pc = continuation s) s u)
    (inside : u.pc ≠ continuation s) :
    u.status = .Running ∧ ∃ i, (program s.pc).fetchMem u.mem u.pc = some i ∧
      StepsUntil (program s.pc) (fun st => st.pc = continuation s)
        ((program s.pc).evalInst i u) (Classical.choose (native_progress entry children)) := by
  let h := native_progress entry children
  let t := Classical.choose h
  have facts := Classical.choose_spec h
  have tail := facts.2.2 u run
  cases tail with
  | refl => exact (inside facts.1).elim
  | @step current next final away head rest =>
    cases head with
    | exec live fetched => exact ⟨live,_,fetched,rest⟩
    | halt_unmapped live fetched hooks =>
      have nextLive := until_starts_live rest facts.2.1
      contradiction
    | extern live hooks =>
      simp [program, Program.externAt?, Program.hookAtOff?, Program.ofWords] at hooks
    | extern_fault live hooks =>
      simp [program, Program.externAt?, Program.hookAtOff?, Program.ofWords] at hooks

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem copy_replay_until {base child stop outer : Address} {s t : State}
    {events : List Discv5.Copy.ARM64.Observation}
    (run : Discv5.Copy.ARM64.Replay child stop s events t)
    (image : ∀ event ∈ events, event.instruction ∈ Discv5.Copy.ARM64.instructions)
    (away : ∀ event ∈ events, event.pc ≠ outer) :
    StepsUntil (program base) (fun st => st.pc = outer) s t := by
  induction run with
  | done => exact .refl _
  | @next s final i trace running inside fetched tail ih =>
    have valid : i ∈ Discv5.Copy.ARM64.instructions := by
      have h := image (Discv5.Copy.ARM64.observe s i) (by simp)
      simp only [Discv5.Copy.ARM64.observe] at h
      repeat' split at h <;> simp_all
    have fetch : (program base).fetchMem s.mem s.pc = some i := by
      simpa [program, Discv5.Copy.ARM64.program, Program.fetchMem, Program.externAt?,
        Program.hookAtOff?, Program.ofWords] using fetched
    have head : Step (program base) s ((Discv5.Copy.ARM64.program child).evalInst i s) := by
      rw [copy_instruction_handler base child i valid]
      exact .exec running fetch
    have noStop : s.pc ≠ outer := by
      have h := away (Discv5.Copy.ARM64.observe s i) (by simp)
      simp only [Discv5.Copy.ARM64.observe] at h
      repeat' split at h <;> simp_all
    apply StepsUntil.step noStop head
    apply ih
    · intro event member
      exact image event (by simp [member])
    · intro event member
      exact away event (by simp [member])


theorem zero_replay_until {base child stop outer : Address} {s t : State}
    {events : List Discv5.Zero.ARM64.Observation}
    (run : Discv5.Zero.ARM64.Replay child stop s events t)
    (image : ∀ event ∈ events, event.instruction ∈ Discv5.Zero.ARM64.instructions)
    (away : ∀ event ∈ events, event.pc ≠ outer) :
    StepsUntil (program base) (fun st => st.pc = outer) s t := by
  induction run with
  | done => exact .refl _
  | @next s final i trace running inside fetched tail ih =>
    have valid : i ∈ Discv5.Zero.ARM64.instructions := by
      have h := image (Discv5.Zero.ARM64.observe s i) (by simp)
      simp only [Discv5.Zero.ARM64.observe] at h
      repeat' split at h <;> simp_all
    have fetch : (program base).fetchMem s.mem s.pc = some i := by
      simpa [program, Discv5.Zero.ARM64.program, Program.fetchMem, Program.externAt?,
        Program.hookAtOff?, Program.ofWords] using fetched
    have head : Step (program base) s ((Discv5.Zero.ARM64.program child).evalInst i s) := by
      rw [zero_instruction_handler base child i valid]
      exact .exec running fetch
    have noStop : s.pc ≠ outer := by
      have h := away (Discv5.Zero.ARM64.observe s i) (by simp)
      simp only [Discv5.Zero.ARM64.observe] at h
      repeat' split at h <;> simp_all
    apply StepsUntil.step noStop head
    apply ih
    · intro event member
      exact image event (by simp [member])
    · intro event member
      exact away event (by simp [member])



theorem endpoint_replay_until {base child stop outer : Address} {s t : State}
    {events : List Discv5.ENREndpoint.ARM64.Observation}
    (run : Discv5.ENREndpoint.ARM64.Replay child stop s events t)
    (image : ∀ event ∈ events, event.instruction ∈ Discv5.ENREndpoint.ARM64.instructions)
    (away : ∀ event ∈ events, event.pc ≠ outer) :
    StepsUntil (program base) (fun st => st.pc = outer) s t := by
  induction run with
  | done => exact .refl _
  | @next s final i trace running inside fetched tail ih =>
    have valid : i ∈ Discv5.ENREndpoint.ARM64.instructions := by
      have h := image (Discv5.ENREndpoint.ARM64.observe s i) (by simp)
      simp only [Discv5.ENREndpoint.ARM64.observe] at h
      repeat' split at h <;> simp_all
    have fetch : (program base).fetchMem s.mem s.pc = some i := by
      simpa [program, Discv5.ENREndpoint.ARM64.program, Program.fetchMem, Program.externAt?,
        Program.hookAtOff?, Program.ofWords] using fetched
    have head : Step (program base) s ((Discv5.ENREndpoint.ARM64.program child).evalInst i s) := by
      rw [endpoint_instruction_handler base child i valid]
      exact .exec running fetch
    have noStop : s.pc ≠ outer := by
      have h := away (Discv5.ENREndpoint.ARM64.observe s i) (by simp)
      simp only [Discv5.ENREndpoint.ARM64.observe] at h
      repeat' split at h <;> simp_all
    apply StepsUntil.step noStop head
    apply ih
    · intro event member
      exact image event (by simp [member])
    · intro event member
      exact away event (by simp [member])



end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem equal_replay_until {base child outer : Address} {s t : State}
    {events : List Discv5.Model.ByteEqual.ARM64.Observation}
    (run : Discv5.Model.ByteEqual.ARM64.Replay child s events t)
    (away : ∀ event ∈ events, event.1 ≠ outer) :
    StepsUntil (program base) (fun st => st.pc = outer) s t := by
  induction run with
  | done => exact .refl _
  | @next current final tail site here live fetch rest ih =>
    have fetch' : (program base).fetchMem current.mem current.pc = some Discv5.Model.ByteEqual.ARM64.instructions[site.val]! := by
      simpa [program, Discv5.Model.ByteEqual.ARM64.program, Program.fetchMem, Program.externAt?,
        Program.hookAtOff?, Program.ofWords] using fetch
    have head : Step (program base) current ((Discv5.Model.ByteEqual.ARM64.program child).evalInst
        Discv5.Model.ByteEqual.ARM64.instructions[site.val]! current) := by
      rw [equal_handler base child site]
      exact .exec live fetch'
    have noStop : current.pc ≠ outer := by
      exact away (Discv5.Model.ByteEqual.ARM64.observe Discv5.Model.ByteEqual.ARM64.instructions[site.val]! current) (by simp)
    apply StepsUntil.step noStop head
    apply ih
    intro event member
    exact away event (by simp [member])


theorem count_replay_until {base child outer : Address} {s t : State}
    {events : List Discv5.Model.NodeCount.ARM64.Observation}
    (run : Discv5.Model.NodeCount.ARM64.Replay child s events t)
    (away : ∀ event ∈ events, event.1 ≠ outer) :
    StepsUntil (program base) (fun st => st.pc = outer) s t := by
  induction run with
  | done => exact .refl _
  | @next current final tail site here live fetch rest ih =>
    have fetch' : (program base).fetchMem current.mem current.pc = some Discv5.Model.NodeCount.ARM64.instructions[site.val]! := by
      simpa [program, Discv5.Model.NodeCount.ARM64.program, Program.fetchMem, Program.externAt?,
        Program.hookAtOff?, Program.ofWords] using fetch
    have head : Step (program base) current ((Discv5.Model.NodeCount.ARM64.program child).evalInst
        Discv5.Model.NodeCount.ARM64.instructions[site.val]! current) := by
      rw [count_handler base child site]
      exact .exec live fetch'
    have noStop : current.pc ≠ outer := by
      exact away (Discv5.Model.NodeCount.ARM64.observe Discv5.Model.NodeCount.ARM64.instructions[site.val]! current) (by simp)
    apply StepsUntil.step noStop head
    apply ih
    intro event member
    exact away event (by simp [member])


end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem find_replay_until {base child stop outer : Address} {s t : State}
    {events : List Discv5.NodeFind.ARM64.Access}
    (run : Discv5.NodeFind.ARM64.Replay child stop s events t)
    (away : ∀ event ∈ events, event.pc ≠ outer) :
    StepsUntil (program base) (fun st => st.pc = outer) s t := by
  induction run with
  | done => exact .refl _
  | @next current final i trace live inside fetched tail ih =>
    have noStop : current.pc ≠ outer := by
      have h := away (Discv5.NodeFind.ARM64.observe current i) (by simp)
      simp only [Discv5.NodeFind.ARM64.observe, Discv5.Bucket.ARM64.observe] at h
      repeat' split at h <;> simp_all
    have head : Step (program base) current ((Discv5.NodeFind.ARM64.program child).evalInst i current) := by
      apply native_step_transfer (p:=Discv5.NodeFind.ARM64.program child) (q:=program base) (fun _ => rfl) rfl
      exact .exec live fetched
    apply StepsUntil.step noStop head
    apply ih
    intro event member
    exact away event (by simp [member])

theorem fits_replay_until {base child stop outer : Address} {s t : State}
    {events : List Discv5.IPFits.ARM64.Access}
    (run : Discv5.IPFits.ARM64.NativeReplay child stop s events t)
    (away : ∀ event ∈ events, event.pc ≠ outer) :
    StepsUntil (program base) (fun st => st.pc = outer) s t := by
  induction run with
  | done => exact .refl _
  | @next current final i trace live inside fetched tail ih =>
    have noStop : current.pc ≠ outer := by
      have h := away (Discv5.IPFits.ARM64.observe current i) (by simp)
      simp only [Discv5.IPFits.ARM64.observe, Discv5.Bucket.ARM64.observe] at h
      repeat' split at h <;> simp_all
    have head : Step (program base) current ((Discv5.IPFits.ARM64.program child).evalInst i current) := by
      apply native_step_transfer (p:=Discv5.IPFits.ARM64.program child) (q:=program base) (fun _ => rfl) rfl
      exact .exec live fetched
    apply StepsUntil.step noStop head
    apply ih
    intro event member
    exact away event (by simp [member])

theorem bucket_replay_until {base child stop outer : Address} {s t : State}
    {events : List Discv5.Bucket.ARM64.Access}
    (run : Discv5.Bucket.ARM64.Replay child stop s events t)
    (away : ∀ event ∈ events, event.pc ≠ outer) :
    StepsUntil (program base) (fun st => st.pc = outer) s t := by
  induction run with
  | done => exact .refl _
  | @next current final i trace live inside fetched tail ih =>
    have noStop : current.pc ≠ outer := by
      have h := away (Discv5.Bucket.ARM64.observe current i) (by simp)
      simp only [Discv5.Bucket.ARM64.observe] at h
      repeat' split at h <;> simp_all
    have head : Step (program base) current ((Discv5.Bucket.ARM64.program child).evalInst i current) := by
      apply native_step_transfer (p:=Discv5.Bucket.ARM64.program child) (q:=program base) (fun _ => rfl) rfl
      exact .exec live fetched
    apply StepsUntil.step noStop head
    apply ih
    intro event member
    exact away event (by simp [member])

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem child_until {base outer : Address} {s t : State} {kind : Child}
    {events : List (Observation kind)} (children : CheckedChildren)
    (ready : ChildEntry s kind) (completed : ChildCompleted s t kind events)
    (away : ∀ event ∈ events, childEventPC kind event ≠ outer) :
    StepsUntil (program base) (fun st => st.pc = outer) s t := by
  cases kind with
  | endpoint => exact endpoint_replay_until completed.1 ((children.endpoint.effects s t events ready completed).2) away
  | zero => exact zero_replay_until completed.1 ((children.zero.effects s t events ready completed).2) away
  | copy => exact copy_replay_until completed.1 ((children.copy.effects s t events ready completed).2) away
  | find => exact find_replay_until completed.1 away
  | fits => exact fits_replay_until completed.1 away
  | bucket => exact bucket_replay_until completed.1 away
  | equal => exact equal_replay_until completed.1 away
  | count => exact count_replay_until completed.1 away

theorem append_until {p : Program} {stop : State → Prop} {s u t : State}
    (head : StepsUntil p stop s u) (tail : StepsUntil p stop u t) : StepsUntil p stop s t := by
  induction head with
  | refl => exact tail
  | step away first _ ih => exact .step away first (ih tail)

theorem Replay.nativeUntil {base stop : Address} {s t : State} {events : List Event}
    (children : CheckedChildren) (run : Replay base stop s events t)
    (away : ∀ event ∈ events, eventPC event ≠ stop) :
    StepsUntil (program base) (fun st => st.pc = stop) s t := by
  induction run with
  | done => exact .refl _
  | next _ live inside _ fetched _ ih =>
    apply StepsUntil.step inside (.exec live fetched)
    apply ih
    intro event member
    exact away event (by simp [member])
  | @child s u t events kind observed site bound pc link ready native tail ih =>
    have childAway : ∀ event ∈ observed, childEventPC kind event ≠ stop := by
      intro event member
      exact away (.child kind event) (by simp [member])
    apply append_until (child_until children ready native childAway)
    apply ih
    intro event member
    exact away event (by simp [member])

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem equal_trace_sites {base : Address} {s t : State}
    {events : List Discv5.Model.ByteEqual.ARM64.Observation}
    (run : Discv5.Model.ByteEqual.ARM64.Replay base s events t) :
    ∀ e ∈ events, ∃ site : Fin 11, e.1 = base+BitVec.ofNat 64 (4*site.val) := by
  induction run with
  | done => simp
  | next site here _ _ _ ih =>
    intro e member
    rcases List.mem_cons.mp member with same | later
    · subst e
      exact ⟨site,here⟩
    · exact ih e later

theorem count_trace_sites {base : Address} {s t : State}
    {events : List Discv5.Model.NodeCount.ARM64.Observation}
    (run : Discv5.Model.NodeCount.ARM64.Replay base s events t) :
    ∀ e ∈ events, ∃ site : Fin 29, e.1 = base+BitVec.ofNat 64 (4*site.val) := by
  induction run with
  | done => simp
  | next site here _ _ _ ih =>
    intro e member
    rcases List.mem_cons.mp member with same | later
    · subst e
      exact ⟨site,here⟩
    · exact ih e later

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

private theorem child_code_member (s : State) (kind : Child) : childCode s kind ∈ codeRegions s := by
  cases kind <;> simp [codeRegions]

private theorem child_offset_contains {initial : State} (entry : Entry initial enr) (kind : Child)
    {n : Nat} (fit : n < childExtent kind) :
    (childCode initial kind).Contains (childPC initial.pc kind+BitVec.ofNat 64 n) :=
  Discv5.Bucket.ARM64.offset_in (entry.textValid _ (child_code_member initial kind)) fit

theorem child_events_away {initial s t : State} {kind : Child} {events : List (Observation kind)}
    (entry : Entry initial enr) (children : CheckedChildren) (pc : s.pc = childPC initial.pc kind)
    (ready : ChildEntry s kind) (completed : ChildCompleted s t kind events) :
    ∀ event ∈ events, childEventPC kind event ≠ continuation initial := by
  intro event member same
  cases kind with
  | endpoint =>
    have grant := (children.endpoint.memorySafety s t events ready completed).1 event member
    have hit := (grant.2.1 0 (by decide)).1
    have hit' : (childCode initial .endpoint).Contains event.pc := by
      simpa [Discv5.ENREndpoint.ARM64.code,childCode,childExtent,pc] using hit
    exact entry.returnOutside _ (child_code_member initial .endpoint) (same ▸ hit')
  | zero =>
    have grant := (children.zero.memorySafety s t events ready completed).1 event member
    obtain ⟨j,jfit,addr⟩ := (grant.2.1 0 (by decide)).1
    have hit := child_offset_contains entry .zero (n:=j) (by simpa [childExtent] using jfit)
    have hit' : (childCode initial .zero).Contains event.pc := by
      simp only [BitVec.add_zero,pc] at addr
      rw [addr]
      exact hit
    exact entry.returnOutside _ (child_code_member initial .zero) (same ▸ hit')
  | copy =>
    have grant := (children.copy.memorySafety s t events ready completed).1 event member
    obtain ⟨j,jfit,addr⟩ := (grant.2.1 0 (by decide)).1
    have hit := child_offset_contains entry .copy (n:=j) (by simpa [childExtent] using jfit)
    have hit' : (childCode initial .copy).Contains event.pc := by
      simp only [BitVec.add_zero,pc] at addr
      rw [addr]
      exact hit
    exact entry.returnOutside _ (child_code_member initial .copy) (same ▸ hit')
  | equal =>
    obtain ⟨site,here⟩ := equal_trace_sites completed.1 event member
    have hit := child_offset_contains entry .equal (n:=4*site.val) (by have h := site.isLt; simp [childExtent]; omega)
    have hit' : (childCode initial .equal).Contains event.1 := by rw [here,pc]; exact hit
    exact entry.returnOutside _ (child_code_member initial .equal) (same ▸ hit')
  | count =>
    obtain ⟨site,here⟩ := count_trace_sites completed.1 event member
    have hit := child_offset_contains entry .count (n:=4*site.val) (by have h := site.isLt; simp [childExtent]; omega)
    have hit' : (childCode initial .count).Contains event.1 := by rw [here,pc]; exact hit
    exact entry.returnOutside _ (child_code_member initial .count) (same ▸ hit')
  | find =>
    have grant := (children.find.memorySafety s t events ready completed).1 event member
    have hit := grant.1 0 (by decide)
    simp only [BitVec.add_zero] at hit
    rcases hit with caller | callee
    · have hit' : (childCode initial .find).Contains event.pc := by
        simpa [Discv5.NodeFind.ARM64.callerCode,childCode,childExtent,pc] using caller
      exact entry.returnOutside _ (child_code_member initial .find) (same ▸ hit')
    · have hit' : (childCode initial .equal).Contains event.pc := by
        simpa [Discv5.NodeFind.ARM64.calleeCode,childCode,childExtent,pc,find_to_equal] using callee
      exact entry.returnOutside _ (child_code_member initial .equal) (same ▸ hit')
  | fits =>
    have grant := (children.fits.memorySafety s t events ready completed).1 event member
    rcases grant.1.2 with caller | lan | pref
    · have hit := caller 0 (by decide)
      have hit' : (childCode initial .fits).Contains event.pc := by
        simpa [Discv5.IPFits.ARM64.callerCode,childCode,childExtent,pc] using hit
      exact entry.returnOutside _ (child_code_member initial .fits) (same ▸ hit')
    · have hit := lan 0 (by decide)
      have hit' : (lanCode initial).Contains event.pc := by simpa [Discv5.IPFits.ARM64.lanCode,lanCode,pc] using hit
      exact entry.returnOutside (lanCode initial) (by simp [codeRegions]) (by simpa [childEventPC] using same ▸ hit')
    · have hit := pref 0 (by decide)
      have hit' : (prefixCode initial).Contains event.pc := by simpa [Discv5.IPFits.ARM64.prefixCode,prefixCode,pc] using hit
      exact entry.returnOutside (prefixCode initial) (by simp [codeRegions]) (by simpa [childEventPC] using same ▸ hit')
  | bucket =>
    have grant := (children.bucket.memorySafety s t events ready completed).1 event member
    rcases grant.1 with caller | callee
    · have hit := caller 0 (by decide)
      have hit' : (childCode initial .bucket).Contains event.pc := by
        simpa [Discv5.Bucket.ARM64.callerCode,childCode,childExtent,pc] using hit
      exact entry.returnOutside _ (child_code_member initial .bucket) (same ▸ hit')
    · have hit := callee 0 (by decide)
      have hit' : (logCode initial).Contains event.pc := by simpa [Discv5.Bucket.ARM64.calleeCode,logCode,pc] using hit
      exact entry.returnOutside (logCode initial) (by simp [codeRegions]) (by simpa [childEventPC] using same ▸ hit')

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

private theorem observe_pc (s : State) (i : Instr) : (observe s i).pc = s.pc := by
  cases i <;> simp [observe,Discv5.Bucket.ARM64.observe] <;> repeat' split <;> rfl

theorem Replay.events_away {initial s t : State} {events : List Event}
    (entry : Entry initial enr) (children : CheckedChildren)
    (run : Replay initial.pc (continuation initial) s events t) :
    ∀ event ∈ events, eventPC event ≠ continuation initial := by
  induction run with
  | done => simp
  | next i live inside pc fetch tail ih =>
    intro event member
    rcases List.mem_cons.mp member with same | later
    · subst event
      simpa [eventPC,observe_pc] using inside
    · exact ih event later
  | @child s u t events kind observed site bound pc link ready native tail ih =>
    intro event member
    rcases List.mem_append.mp member with first | rest
    · obtain ⟨value,inTrace,rfl⟩ := List.mem_map.mp first
      exact child_events_away entry children pc ready native value inTrace
    · exact ih event rest

theorem completed_native_until {s t : State} {events : List Event}
    (entry : Entry s enr) (children : CheckedChildren) (run : Completed s t events) :
    StepsUntil (program s.pc) (fun st => st.pc = continuation s) s t :=
  run.1.nativeUntil children (run.1.events_away entry children)

/-- Every actual first native return is the uniquely completed wrapper run,
so its ABI and reference effects are those of `Executed`. -/
theorem native_first_return_spec {s u : State}
    (entry : Entry s enr) (children : CheckedChildren)
    (run : StepsUntil (program s.pc) (fun st => st.pc = continuation s) s u)
    (returned : u.pc = continuation s) : ∃ events, Executed s u enr events := by
  obtain ⟨t,events,executed⟩ := execute entry children
  have finished := completed_native_until entry children executed.completed
  have suffix := native_prefix_extends finished executed.completed.2.1 run
  have same : u=t := by
    cases suffix with
    | refl => rfl
    | step inside => exact (inside returned).elim
  subst u
  exact ⟨events,executed⟩

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem native_install_fields {s u : State} {i : Nat} {marker bucket : BitVec 8}
    {endpoint : Discv5.ENREndpoint.Endpoint} (entry : Entry s enr) (children : CheckedChildren)
    (run : StepsUntil (program s.pc) (fun st => st.pc = continuation s) s u)
    (returned : u.pc = continuation s)
    (decision : reference (view s) (decodedRecord s enr) = .install i marker bucket endpoint) :
    u.readReg64 .x0 = slotAddress (view s) i ∧ NativePayloadProvenance s enr u.mem i ∧
    Discv5.ENREndpoint.ARM64.readEndpoint u.mem (slotAddress (view s) i+72#64) = endpoint ∧
    Discv5.Copy.ARM64.readBytes u.mem (slotAddress (view s) i+104#64) 2 = [marker,bucket] ∧
    u.mem.read64 (slotAddress (view s) i+112#64) = incomingSequence enr ∧
    u.mem.read64 (slotAddress (view s) i+120#64) = now s ∧
    u.mem.read64 (slotAddress (view s) i+128#64) = now s ∧
    u.mem.read64 (slotAddress (view s) i+136#64) = recordLengthWord s ∧
    ∀ n, ((65≤n ∧ n<72) ∨ (106≤n ∧ n<112) ∨ (144+recordLength s≤n ∧ n<448)) →
      u.mem.read8 (slotAddress (view s) i+BitVec.ofNat 64 n) = 0 := by
  obtain ⟨events,executed⟩ := native_first_return_spec entry children run returned
  have complete := executed.completed
  have payload := completed_write_provenance entry children complete (.inr ⟨marker,bucket,endpoint,decision⟩)
  have metadata := completed_install_metadata entry children complete decision
  have stamps := completed_install_timestamps entry children complete decision
  exact ⟨payload.1,payload.2,completed_install_endpoint entry children complete decision,
    completed_install_reference_tags entry children complete decision,metadata.1,stamps.1,stamps.2,metadata.2,
    fun _ padding => completed_install_padding entry children complete decision padding⟩

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem native_refresh_fields {s u : State} {i : Nat} {endpoint : Discv5.ENREndpoint.Endpoint}
    (entry : Entry s enr) (children : CheckedChildren)
    (run : StepsUntil (program s.pc) (fun st => st.pc = continuation s) s u)
    (returned : u.pc = continuation s)
    (decision : reference (view s) (decodedRecord s enr) = .refresh i endpoint) :
    u.readReg64 .x0 = slotAddress (view s) i ∧ NativePayloadProvenance s enr u.mem i ∧
    Discv5.ENREndpoint.ARM64.readEndpoint u.mem (slotAddress (view s) i+72#64) = endpoint ∧
    u.mem.read64 (slotAddress (view s) i+112#64) = incomingSequence enr ∧
    u.mem.read64 (slotAddress (view s) i+136#64) = recordLengthWord s ∧
    ∀ off len, ((65≤off ∧ off+len≤72) ∨ (104≤off ∧ off+len≤112) ∨
      (120≤off ∧ off+len≤136) ∨ (144+recordLength s≤off ∧ off+len≤448)) →
      Discv5.Copy.ARM64.readBytes u.mem (slotAddress (view s) i+BitVec.ofNat 64 off) len =
      Discv5.Copy.ARM64.readBytes s.mem (slotAddress (view s) i+BitVec.ofNat 64 off) len := by
  obtain ⟨events,executed⟩ := native_first_return_spec entry children run returned
  have complete := executed.completed
  have payload := completed_write_provenance entry children complete (.inl ⟨endpoint,decision⟩)
  have metadata := completed_refresh_metadata entry children complete decision
  exact ⟨payload.1,payload.2,completed_refresh_endpoint entry children complete decision,
    metadata.1,metadata.2,fun _ _ gap => completed_refresh_unchanged_gaps entry children complete decision gap⟩

theorem native_rollback {s u : State} (entry : Entry s enr) (children : CheckedChildren)
    (run : StepsUntil (program s.pc) (fun st => st.pc = continuation s) s u)
    (returned : u.pc = continuation s)
    (readonly : reference (view s) (decodedRecord s enr) = .omit ∨
      ∃ i, reference (view s) (decodedRecord s enr) = .retain i) :
    (∀ a, (stateHeader s).Contains a → u.mem.cells a = s.mem.cells a) ∧
    (∀ a, (tableLoan s).Contains a → u.mem.cells a = s.mem.cells a) ∧
    ∀ a, u.mem.perm a = s.mem.perm a := by
  obtain ⟨events,executed⟩ := native_first_return_spec entry children run returned
  have state := completed_read_only_state entry children executed.completed readonly
  exact ⟨state.1,state.2,(completed_read_only entry children executed.completed readonly).2⟩

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- A reference-correct native first return exists and every finite native
prefix extends to that very same return. -/
theorem native_correct_and_progress {s : State} (entry : Entry s enr) (children : CheckedChildren) :
    ∃ t events, Executed s t enr events ∧
      StepsUntil (program s.pc) (fun st => st.pc = continuation s) s t ∧
      ∀ u, StepsUntil (program s.pc) (fun st => st.pc = continuation s) s u →
        StepsUntil (program s.pc) (fun st => st.pc = continuation s) u t := by
  obtain ⟨t,events,executed⟩ := execute entry children
  have completed := completed_native_until entry children executed.completed
  exact ⟨t,events,executed,completed,fun _ segment =>
    native_prefix_extends completed executed.completed.2.1 segment⟩

theorem native_memory_frame {s u : State} (entry : Entry s enr) (children : CheckedChildren)
    (run : StepsUntil (program s.pc) (fun st => st.pc = continuation s) s u)
    (returned : u.pc = continuation s) :
    (∀ a, ¬(stack s).Contains a → ¬(tableLoan s).Contains a →
      ¬(refreshLoan s).Contains a → u.mem.cells a = s.mem.cells a) ∧
    (∀ a, u.mem.perm a = s.mem.perm a) := by
  obtain ⟨events,executed⟩ := native_first_return_spec entry children run returned
  exact completed_memory_frame entry children executed.completed

theorem native_input_frame {s u : State} (entry : Entry s enr) (children : CheckedChildren)
    (run : StepsUntil (program s.pc) (fun st => st.pc = continuation s) s u)
    (returned : u.pc = continuation s)
    (r : Region) (input : r ∈ [scratch s,enrInput s,recordHeader s,recordPayload s]) :
    ∀ a, r.Contains a → u.mem.cells a = s.mem.cells a := by
  obtain ⟨events,executed⟩ := native_first_return_spec entry children run returned
  exact completed_input_frame entry children executed.completed r input

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem RetiresUntil.append {p : Program} {stop : State → Prop} {n m : Nat} {s u t : State}
    (head : RetiresUntil p stop n s u) (tail : RetiresUntil p stop m u t) :
    RetiresUntil p stop (n+m) s t := by
  induction head with
  | done => simpa using tail
  | next away step _ ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using RetiresUntil.next away step (ih tail)

theorem RetiresUntil.native {p : Program} {stop : State → Prop} {n : Nat} {s t : State}
    (run : RetiresUntil p stop n s t) : StepsUntil p stop s t := by
  induction run with
  | done => exact .refl _
  | next away step _ ih => exact .step away step ih

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem copy_replay_retires {base child stop outer : Address} {s t : State}
    {events : List Discv5.Copy.ARM64.Observation}
    (run : Discv5.Copy.ARM64.Replay child stop s events t)
    (image : ∀ event ∈ events, event.instruction ∈ Discv5.Copy.ARM64.instructions)
    (away : ∀ event ∈ events, event.pc ≠ outer) :
    RetiresUntil (program base) (fun st => st.pc = outer) events.length s t := by
  induction run with
  | done => exact .done _
  | @next s final i trace running inside fetched tail ih =>
    have valid : i ∈ Discv5.Copy.ARM64.instructions := by
      have h := image (Discv5.Copy.ARM64.observe s i) (by simp)
      simp only [Discv5.Copy.ARM64.observe] at h
      repeat' split at h <;> simp_all
    have fetch : (program base).fetchMem s.mem s.pc = some i := by
      simpa [program, Discv5.Copy.ARM64.program, Program.fetchMem, Program.externAt?,
        Program.hookAtOff?, Program.ofWords] using fetched
    have head : Step (program base) s ((Discv5.Copy.ARM64.program child).evalInst i s) := by
      rw [copy_instruction_handler base child i valid]
      exact .exec running fetch
    have noStop : s.pc ≠ outer := by
      have h := away (Discv5.Copy.ARM64.observe s i) (by simp)
      simp only [Discv5.Copy.ARM64.observe] at h
      repeat' split at h <;> simp_all
    apply RetiresUntil.next noStop head
    apply ih
    · intro event member
      exact image event (by simp [member])
    · intro event member
      exact away event (by simp [member])



theorem zero_replay_retires {base child stop outer : Address} {s t : State}
    {events : List Discv5.Zero.ARM64.Observation}
    (run : Discv5.Zero.ARM64.Replay child stop s events t)
    (image : ∀ event ∈ events, event.instruction ∈ Discv5.Zero.ARM64.instructions)
    (away : ∀ event ∈ events, event.pc ≠ outer) :
    RetiresUntil (program base) (fun st => st.pc = outer) events.length s t := by
  induction run with
  | done => exact .done _
  | @next s final i trace running inside fetched tail ih =>
    have valid : i ∈ Discv5.Zero.ARM64.instructions := by
      have h := image (Discv5.Zero.ARM64.observe s i) (by simp)
      simp only [Discv5.Zero.ARM64.observe] at h
      repeat' split at h <;> simp_all
    have fetch : (program base).fetchMem s.mem s.pc = some i := by
      simpa [program, Discv5.Zero.ARM64.program, Program.fetchMem, Program.externAt?,
        Program.hookAtOff?, Program.ofWords] using fetched
    have head : Step (program base) s ((Discv5.Zero.ARM64.program child).evalInst i s) := by
      rw [zero_instruction_handler base child i valid]
      exact .exec running fetch
    have noStop : s.pc ≠ outer := by
      have h := away (Discv5.Zero.ARM64.observe s i) (by simp)
      simp only [Discv5.Zero.ARM64.observe] at h
      repeat' split at h <;> simp_all
    apply RetiresUntil.next noStop head
    apply ih
    · intro event member
      exact image event (by simp [member])
    · intro event member
      exact away event (by simp [member])




theorem endpoint_replay_retires {base child stop outer : Address} {s t : State}
    {events : List Discv5.ENREndpoint.ARM64.Observation}
    (run : Discv5.ENREndpoint.ARM64.Replay child stop s events t)
    (image : ∀ event ∈ events, event.instruction ∈ Discv5.ENREndpoint.ARM64.instructions)
    (away : ∀ event ∈ events, event.pc ≠ outer) :
    RetiresUntil (program base) (fun st => st.pc = outer) events.length s t := by
  induction run with
  | done => exact .done _
  | @next s final i trace running inside fetched tail ih =>
    have valid : i ∈ Discv5.ENREndpoint.ARM64.instructions := by
      have h := image (Discv5.ENREndpoint.ARM64.observe s i) (by simp)
      simp only [Discv5.ENREndpoint.ARM64.observe] at h
      repeat' split at h <;> simp_all
    have fetch : (program base).fetchMem s.mem s.pc = some i := by
      simpa [program, Discv5.ENREndpoint.ARM64.program, Program.fetchMem, Program.externAt?,
        Program.hookAtOff?, Program.ofWords] using fetched
    have head : Step (program base) s ((Discv5.ENREndpoint.ARM64.program child).evalInst i s) := by
      rw [endpoint_instruction_handler base child i valid]
      exact .exec running fetch
    have noStop : s.pc ≠ outer := by
      have h := away (Discv5.ENREndpoint.ARM64.observe s i) (by simp)
      simp only [Discv5.ENREndpoint.ARM64.observe] at h
      repeat' split at h <;> simp_all
    apply RetiresUntil.next noStop head
    apply ih
    · intro event member
      exact image event (by simp [member])
    · intro event member
      exact away event (by simp [member])




theorem equal_replay_retires {base child outer : Address} {s t : State}
    {events : List Discv5.Model.ByteEqual.ARM64.Observation}
    (run : Discv5.Model.ByteEqual.ARM64.Replay child s events t)
    (away : ∀ event ∈ events, event.1 ≠ outer) :
    RetiresUntil (program base) (fun st => st.pc = outer) events.length s t := by
  induction run with
  | done => exact .done _
  | @next current final tail site here live fetch rest ih =>
    have fetch' : (program base).fetchMem current.mem current.pc = some Discv5.Model.ByteEqual.ARM64.instructions[site.val]! := by
      simpa [program, Discv5.Model.ByteEqual.ARM64.program, Program.fetchMem, Program.externAt?,
        Program.hookAtOff?, Program.ofWords] using fetch
    have head : Step (program base) current ((Discv5.Model.ByteEqual.ARM64.program child).evalInst
        Discv5.Model.ByteEqual.ARM64.instructions[site.val]! current) := by
      rw [equal_handler base child site]
      exact .exec live fetch'
    have noStop : current.pc ≠ outer := by
      exact away (Discv5.Model.ByteEqual.ARM64.observe Discv5.Model.ByteEqual.ARM64.instructions[site.val]! current) (by simp)
    apply RetiresUntil.next noStop head
    apply ih
    intro event member
    exact away event (by simp [member])



theorem count_replay_retires {base child outer : Address} {s t : State}
    {events : List Discv5.Model.NodeCount.ARM64.Observation}
    (run : Discv5.Model.NodeCount.ARM64.Replay child s events t)
    (away : ∀ event ∈ events, event.1 ≠ outer) :
    RetiresUntil (program base) (fun st => st.pc = outer) events.length s t := by
  induction run with
  | done => exact .done _
  | @next current final tail site here live fetch rest ih =>
    have fetch' : (program base).fetchMem current.mem current.pc = some Discv5.Model.NodeCount.ARM64.instructions[site.val]! := by
      simpa [program, Discv5.Model.NodeCount.ARM64.program, Program.fetchMem, Program.externAt?,
        Program.hookAtOff?, Program.ofWords] using fetch
    have head : Step (program base) current ((Discv5.Model.NodeCount.ARM64.program child).evalInst
        Discv5.Model.NodeCount.ARM64.instructions[site.val]! current) := by
      rw [count_handler base child site]
      exact .exec live fetch'
    have noStop : current.pc ≠ outer := by
      exact away (Discv5.Model.NodeCount.ARM64.observe Discv5.Model.NodeCount.ARM64.instructions[site.val]! current) (by simp)
    apply RetiresUntil.next noStop head
    apply ih
    intro event member
    exact away event (by simp [member])



theorem find_replay_retires {base child stop outer : Address} {s t : State}
    {events : List Discv5.NodeFind.ARM64.Access}
    (run : Discv5.NodeFind.ARM64.Replay child stop s events t)
    (away : ∀ event ∈ events, event.pc ≠ outer) :
    RetiresUntil (program base) (fun st => st.pc = outer) events.length s t := by
  induction run with
  | done => exact .done _
  | @next current final i trace live inside fetched tail ih =>
    have noStop : current.pc ≠ outer := by
      have h := away (Discv5.NodeFind.ARM64.observe current i) (by simp)
      simp only [Discv5.NodeFind.ARM64.observe, Discv5.Bucket.ARM64.observe] at h
      repeat' split at h <;> simp_all
    have head : Step (program base) current ((Discv5.NodeFind.ARM64.program child).evalInst i current) := by
      apply native_step_transfer (p:=Discv5.NodeFind.ARM64.program child) (q:=program base) (fun _ => rfl) rfl
      exact .exec live fetched
    apply RetiresUntil.next noStop head
    apply ih
    intro event member
    exact away event (by simp [member])


theorem fits_replay_retires {base child stop outer : Address} {s t : State}
    {events : List Discv5.IPFits.ARM64.Access}
    (run : Discv5.IPFits.ARM64.NativeReplay child stop s events t)
    (away : ∀ event ∈ events, event.pc ≠ outer) :
    RetiresUntil (program base) (fun st => st.pc = outer) events.length s t := by
  induction run with
  | done => exact .done _
  | @next current final i trace live inside fetched tail ih =>
    have noStop : current.pc ≠ outer := by
      have h := away (Discv5.IPFits.ARM64.observe current i) (by simp)
      simp only [Discv5.IPFits.ARM64.observe, Discv5.Bucket.ARM64.observe] at h
      repeat' split at h <;> simp_all
    have head : Step (program base) current ((Discv5.IPFits.ARM64.program child).evalInst i current) := by
      apply native_step_transfer (p:=Discv5.IPFits.ARM64.program child) (q:=program base) (fun _ => rfl) rfl
      exact .exec live fetched
    apply RetiresUntil.next noStop head
    apply ih
    intro event member
    exact away event (by simp [member])


theorem bucket_replay_retires {base child stop outer : Address} {s t : State}
    {events : List Discv5.Bucket.ARM64.Access}
    (run : Discv5.Bucket.ARM64.Replay child stop s events t)
    (away : ∀ event ∈ events, event.pc ≠ outer) :
    RetiresUntil (program base) (fun st => st.pc = outer) events.length s t := by
  induction run with
  | done => exact .done _
  | @next current final i trace live inside fetched tail ih =>
    have noStop : current.pc ≠ outer := by
      have h := away (Discv5.Bucket.ARM64.observe current i) (by simp)
      simp only [Discv5.Bucket.ARM64.observe] at h
      repeat' split at h <;> simp_all
    have head : Step (program base) current ((Discv5.Bucket.ARM64.program child).evalInst i current) := by
      apply native_step_transfer (p:=Discv5.Bucket.ARM64.program child) (q:=program base) (fun _ => rfl) rfl
      exact .exec live fetched
    apply RetiresUntil.next noStop head
    apply ih
    intro event member
    exact away event (by simp [member])


end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem child_retires {base outer : Address} {s t : State} {kind : Child}
    {events : List (Observation kind)} (children : CheckedChildren)
    (ready : ChildEntry s kind) (completed : ChildCompleted s t kind events)
    (away : ∀ event ∈ events, childEventPC kind event ≠ outer) :
    RetiresUntil (program base) (fun st => st.pc = outer) events.length s t := by
  cases kind with
  | endpoint => exact endpoint_replay_retires completed.1 ((children.endpoint.effects s t events ready completed).2) away
  | zero => exact zero_replay_retires completed.1 ((children.zero.effects s t events ready completed).2) away
  | copy => exact copy_replay_retires completed.1 ((children.copy.effects s t events ready completed).2) away
  | find => exact find_replay_retires completed.1 away
  | fits => exact fits_replay_retires completed.1 away
  | bucket => exact bucket_replay_retires completed.1 away
  | equal => exact equal_replay_retires completed.1 away
  | count => exact count_replay_retires completed.1 away

theorem Replay.nativeRetires {base stop : Address} {s t : State} {events : List Event}
    (children : CheckedChildren) (run : Replay base stop s events t)
    (away : ∀ event ∈ events, eventPC event ≠ stop) :
    RetiresUntil (program base) (fun st => st.pc = stop) events.length s t := by
  induction run with
  | done => exact .done _
  | next _ live inside _ fetched _ ih =>
    apply RetiresUntil.next inside (.exec live fetched)
    apply ih
    intro event member
    exact away event (by simp [member])
  | @child s u t events kind observed site bound pc link ready native tail ih =>
    have childAway : ∀ event ∈ observed, childEventPC kind event ≠ stop := by
      intro event member
      exact away (.child kind event) (by simp [member])
    have rest : RetiresUntil (program base) (fun st => st.pc = stop) events.length u t := by
      apply ih
      intro event member
      exact away event (by simp [member])
    simpa using (child_retires children ready native childAway).append rest

theorem completed_native_retires {s t : State} {events : List Event}
    (entry : Entry s enr) (children : CheckedChildren) (run : Completed s t events) :
    RetiresUntil (program s.pc) (fun st => st.pc = continuation s) events.length s t :=
  run.1.nativeRetires children (run.1.events_away entry children)

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem retires_prefix_bound {base stop : Address} {s u t : State} {n total : Nat}
    (finished : RetiresUntil (program base) (fun st => st.pc = stop) total s t)
    (atStop : t.pc = stop)
    (segment : RetiresUntil (program base) (fun st => st.pc = stop) n s u) : n ≤ total := by
  induction finished generalizing n u with
  | done =>
    cases segment with
    | done => exact Nat.le_refl _
    | next away => exact (away atStop).elim
  | next away first rest ih =>
    cases segment with
    | done => omega
    | next _ second more =>
      cases step_unique base first second
      have bound := ih atStop more
      omega

theorem native_prefix_budget_from_trace {s : State} (entry : Entry s enr) (children : CheckedChildren)
    {t : State} {events : List Event} (complete : Completed s t events) :
    ∀ n u, RetiresUntil (program s.pc) (fun st => st.pc = continuation s) n s u → n ≤ events.length := by
  intro n u segment
  exact retires_prefix_bound (completed_native_retires entry children complete) complete.2.1 segment

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- Per-call retirement caps supplied by the checked child contracts. -/
def childRetirementBound (s : State) : Child → Nat
  | .endpoint => 23
  | .equal => Discv5.Requirements.ByteEqual.ARM64.retirementBudget s
  | .find => 105658
  | .fits => 204 * Discv5.IPFits.ARM64.slots + 96
  | .bucket => 58
  | .count => Discv5.Requirements.NodeCount.ARM64.bound
  | .zero => 4 * Discv5.Zero.ARM64.size s + 4
  | .copy => 5 * Discv5.Copy.ARM64.size s + 4

theorem child_retirement_bound {s t : State} {kind : Child} {events : List (Observation kind)}
    (children : CheckedChildren) (ready : ChildEntry s kind) (complete : ChildCompleted s t kind events) :
    events.length ≤ childRetirementBound s kind := by
  cases kind with
  | endpoint =>
    obtain ⟨u,trace,done,bound,_,_,_⟩ := children.endpoint.termination s ready
    obtain ⟨_,same⟩ := child_completed_unique children .endpoint ready complete done
    simpa [childRetirementBound,same] using bound
  | equal =>
    obtain ⟨⟨u,trace,done,_,bound⟩,_⟩ := children.equal.termination s ready
    obtain ⟨_,same⟩ := child_completed_unique children .equal ready complete done
    change events.length ≤ Discv5.Requirements.ByteEqual.ARM64.retirementBudget s
    rw [same]
    exact Nat.le_of_eq bound
  | find =>
    obtain ⟨u,trace,done,bound,_,_,_⟩ := children.find.termination s ready
    obtain ⟨_,same⟩ := child_completed_unique children .find ready complete done
    simpa [childRetirementBound,same] using bound
  | fits =>
    obtain ⟨u,trace,done,bound,_,_⟩ := children.fits.termination s ready
    obtain ⟨_,same⟩ := child_completed_unique children .fits ready complete done
    simpa [childRetirementBound,same] using bound
  | bucket =>
    obtain ⟨u,trace,done,bound,_,_⟩ := children.bucket.termination s ready
    obtain ⟨_,same⟩ := child_completed_unique children .bucket ready complete done
    simpa [childRetirementBound,same] using bound
  | count =>
    obtain ⟨⟨u,trace,done,_,bound⟩,_⟩ := children.count.termination s ready
    obtain ⟨_,same⟩ := child_completed_unique children .count ready complete done
    simpa [childRetirementBound,same] using bound
  | zero =>
    obtain ⟨u,trace,done,_,bound,_⟩ := children.zero.termination s ready
    obtain ⟨_,same⟩ := child_completed_unique children .zero ready complete done
    simpa [childRetirementBound,same] using bound
  | copy =>
    obtain ⟨u,trace,done,_,_,bound,_,_⟩ := children.copy.termination s ready
    obtain ⟨_,same⟩ := child_completed_unique children .copy ready complete done
    simpa [childRetirementBound,same] using bound

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- Each wrapper instruction costs one retirement; each linked call is
charged its checked, argument-dependent child retirement cap. -/
inductive BudgetedReplay (base stop : Address) : State → List Event → Nat → State → Prop where
  | done (s : State) : BudgetedReplay base stop s [] 0 s
  | next {s t : State} {events : List Event} {budget : Nat} (i : Site)
      (live : s.status = .Running) (inside : s.pc ≠ stop) (pc : s.pc = sitePC base i)
      (fetch : (program base).fetchMem s.mem s.pc = some instructions[i.val]!)
      (tail : BudgetedReplay base stop ((program base).evalInst instructions[i.val]! s) events budget t) :
      BudgetedReplay base stop s (.caller (observe s instructions[i.val]!) :: events) (budget+1) t
  | child {s u t : State} {events : List Event} {kind : Child}
      {observed : List (Observation kind)} {budget : Nat} (i : Site)
      (bound : childAt i = some kind) (pc : s.pc = childPC base kind)
      (link : s.readReg64 .lr = sitePC base i+4#64) (ready : ChildEntry s kind)
      (native : ChildCompleted s u kind observed)
      (tail : BudgetedReplay base stop u events budget t) :
      BudgetedReplay base stop s (observed.map (Event.child kind) ++ events)
        (childRetirementBound s kind + budget) t

theorem Replay.budgeted {base stop : Address} {s t : State} {events : List Event}
    (run : Replay base stop s events t) : ∃ budget, BudgetedReplay base stop s events budget t := by
  induction run with
  | done => exact ⟨0,.done _⟩
  | next site live inside pc fetch tail ih =>
    obtain ⟨budget,rest⟩ := ih
    exact ⟨budget+1,.next site live inside pc fetch rest⟩
  | child site bound pc link ready native tail ih =>
    obtain ⟨budget,rest⟩ := ih
    exact ⟨_,.child site bound pc link ready native rest⟩

theorem BudgetedReplay.trace_length {base stop : Address} {s t : State} {events : List Event} {budget : Nat}
    (children : CheckedChildren) (run : BudgetedReplay base stop s events budget t) : events.length ≤ budget := by
  induction run with
  | done => simp
  | next _ _ _ _ _ _ ih => simp only [List.length_cons]; omega
  | child _ _ _ _ ready native _ ih =>
    have bound := child_retirement_bound children ready native
    simp only [List.length_append,List.length_map]
    omega

theorem native_prefix_budget_from_calls {s : State} (entry : Entry s enr) (children : CheckedChildren)
    {t : State} {events : List Event} (complete : Completed s t events) :
    ∃ budget, BudgetedReplay s.pc (continuation s) s events budget t ∧
      ∀ n u, RetiresUntil (program s.pc) (fun st => st.pc = continuation s) n s u → n ≤ budget := by
  obtain ⟨budget,accounted⟩ := complete.1.budgeted
  have bound := accounted.trace_length children
  refine ⟨budget,accounted,?_⟩
  intro n u segment
  exact Nat.le_trans (native_prefix_budget_from_trace entry children complete n u segment) bound

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem fetched_code_grant {p : Program} {m : Memory} {pc : Address} {i : Instr}
    (fetch : p.fetchMem m pc = some i) : pc.toNat%4 = 0 ∧ m.canExec pc 4 = true := by
  constructor
  · by_cases aligned : pc.toNat%4 = 0
    · exact aligned
    · simp [Program.fetchMem,aligned] at fetch
  · cases h : m.canExec pc 4 with
    | false => simp [Program.fetchMem,h] at fetch
    | true => rfl

/-- Every reachable non-returned instruction is fetched from aligned,
executable memory in the actual state at that native prefix. -/
theorem native_prefix_execute_grant {s u : State} (entry : Entry s enr) (children : CheckedChildren)
    (run : StepsUntil (program s.pc) (fun st => st.pc = continuation s) s u)
    (inside : u.pc ≠ continuation s) :
    u.status = .Running ∧ u.pc.toNat%4 = 0 ∧ u.mem.canExec u.pc 4 = true := by
  obtain ⟨live,i,fetched,_⟩ := native_prefix_next entry children run inside
  exact ⟨live,fetched_code_grant fetched⟩

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- A successfully executed scalar load or store has the corresponding data
permission in the actual pre-instruction memory. -/
theorem native_prefix_scalar_data_grants {s u : State} (entry : Entry s enr) (children : CheckedChildren)
    (run : StepsUntil (program s.pc) (fun st => st.pc = continuation s) s u)
    (inside : u.pc ≠ continuation s) :
    (∀ width size signed rt mode,
      (program s.pc).fetchMem u.mem u.pc = some (.ldr width size signed rt mode) →
      u.mem.canRead (evalAddrMode u mode).1 size.bytes = true) ∧
    (∀ size rt mode,
      (program s.pc).fetchMem u.mem u.pc = some (.str size rt mode) →
      u.mem.canWrite (evalAddrMode u mode).1 size.bytes = true) := by
  obtain ⟨_,i,fetched,tail⟩ := native_prefix_next entry children run inside
  have finalLive := (Classical.choose_spec (native_progress entry children)).2.1
  have nextLive := until_starts_live tail finalLive
  constructor
  · intro width size signed rt mode fetchedLoad
    have instruction : i = .ldr width size signed rt mode := Option.some.inj (fetched.symm.trans fetchedLoad)
    subst i
    cases grant : u.mem.canRead (evalAddrMode u mode).1 size.bytes with
    | true => rfl
    | false =>
      simp only [Program.evalInst,execInstWithSvc,execLdr,grant] at nextLive
      split at nextLive <;> simp [State.setStatus] at nextLive
  · intro size rt mode fetchedStore
    have instruction : i = .str size rt mode := Option.some.inj (fetched.symm.trans fetchedStore)
    subst i
    cases grant : u.mem.canWrite (evalAddrMode u mode).1 size.bytes with
    | true => rfl
    | false =>
      simp only [Program.evalInst,execInstWithSvc,execStr,grant] at nextLive
      split at nextLive <;> simp [State.setStatus] at nextLive

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem native_prefix_pair_data_grants {s u : State} (entry : Entry s enr) (children : CheckedChildren)
    (run : StepsUntil (program s.pc) (fun st => st.pc = continuation s) s u)
    (inside : u.pc ≠ continuation s) :
    (∀ rt1 rt2 mode,
      (program s.pc).fetchMem u.mem u.pc = some (.ldp .W64 false rt1 rt2 mode) →
      u.mem.canRead (evalAddrMode u mode).1 8 = true ∧
      u.mem.canRead ((evalAddrMode u mode).1+8#64) 8 = true) ∧
    (∀ rt1 rt2 mode,
      (program s.pc).fetchMem u.mem u.pc = some (.stp .W64 rt1 rt2 mode) →
      u.mem.canWrite (evalAddrMode u mode).1 8 = true ∧
      u.mem.canWrite ((evalAddrMode u mode).1+8#64) 8 = true) := by
  obtain ⟨_,i,fetched,tail⟩ := native_prefix_next entry children run inside
  have finalLive := (Classical.choose_spec (native_progress entry children)).2.1
  have nextLive := until_starts_live tail finalLive
  constructor
  · intro rt1 rt2 mode fetchedLoad
    have instruction : i = .ldp .W64 false rt1 rt2 mode := Option.some.inj (fetched.symm.trans fetchedLoad)
    subst i
    cases a : u.mem.canRead (evalAddrMode u mode).1 8 <;>
      cases b : u.mem.canRead ((evalAddrMode u mode).1+8#64) 8 <;> simp_all [Program.evalInst,execInstWithSvc,execLdp]
    all_goals split at nextLive <;> simp [State.setStatus] at nextLive
  · intro rt1 rt2 mode fetchedStore
    have instruction : i = .stp .W64 rt1 rt2 mode := Option.some.inj (fetched.symm.trans fetchedStore)
    subst i
    cases a : u.mem.canWrite (evalAddrMode u mode).1 8 <;>
      cases b : u.mem.canWrite ((evalAddrMode u mode).1+8#64) 8 <;> simp_all [Program.evalInst,execInstWithSvc,execStp]
    all_goals split at nextLive <;> simp [State.setStatus] at nextLive

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem canWrite_split (m : Memory) (a : Address) (p n : Nat) :
    m.canWrite a (p+n) = (m.canWrite a p && m.canWrite (a+BitVec.ofNat 64 p) n) := by
  unfold Memory.canWrite
  exact Discv5.Zero.ARM64.allPerm_split m a _ p n

theorem native_prefix_observed_data_grants {s u : State} (entry : Entry s enr) (children : CheckedChildren)
    (run : StepsUntil (program s.pc) (fun st => st.pc = continuation s) s u)
    (inside : u.pc ≠ continuation s) :
    ∃ i, (program s.pc).fetchMem u.mem u.pc = some i ∧
      (∀ a n, (observe u i).read = some (a,n) → u.mem.canRead a n = true) ∧
      (∀ a n, (observe u i).write = some (a,n) → u.mem.canWrite a n = true) := by
  obtain ⟨_,i,fetch,_⟩ := native_prefix_next entry children run inside
  have scalar := native_prefix_scalar_data_grants entry children run inside
  have pair := native_prefix_pair_data_grants entry children run inside
  refine ⟨i,fetch,?_,?_⟩
  · intro a n observed
    cases i with
    | ldr width size signed rt mode =>
      simp only [observe,Option.some.injEq,Prod.mk.injEq] at observed
      obtain ⟨rfl,rfl⟩ := observed
      exact scalar.1 width size signed rt mode fetch
    | ldp width signed rt1 rt2 mode =>
      cases width <;> cases signed <;> simp [observe,Discv5.Bucket.ARM64.observe] at observed
      obtain ⟨rfl,rfl⟩ := observed
      have grants := pair.1 rt1 rt2 mode fetch
      change u.mem.canRead (evalAddrMode u mode).1 (8+8) = true
      rw [Discv5.Copy.ARM64.canRead_split,grants.1,grants.2]
      rfl
    | stp width rt1 rt2 mode =>
      cases width <;> simp [observe,Discv5.Bucket.ARM64.observe] at observed
    | _ => simp [observe,Discv5.Bucket.ARM64.observe] at observed
  · intro a n observed
    cases i with
    | str size rt mode =>
      simp only [observe,Option.some.injEq,Prod.mk.injEq] at observed
      obtain ⟨rfl,rfl⟩ := observed
      exact scalar.2 size rt mode fetch
    | stp width rt1 rt2 mode =>
      cases width <;> simp [observe,Discv5.Bucket.ARM64.observe] at observed
      obtain ⟨rfl,rfl⟩ := observed
      have grants := pair.2 rt1 rt2 mode fetch
      change u.mem.canWrite (evalAddrMode u mode).1 (8+8) = true
      rw [canWrite_split,grants.1,grants.2]
      rfl
    | ldp width signed rt1 rt2 mode =>
      cases width <;> cases signed <;> simp [observe,Discv5.Bucket.ARM64.observe] at observed
    | _ => simp [observe,Discv5.Bucket.ARM64.observe] at observed

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem prepared_copy_cap {s v : State} {i off : Nat} {src : Region} {next : Site}
    (setup : CopySetup s v i off src next) (bound : src.size ≤ 300) :
    childRetirementBound v .copy ≤ 1504 := by
  change 5 * (v.readReg64 .x2).toNat + 4 ≤ 1504
  rw [setup.size]
  omega

theorem prepared_zero_cap (s u : State) (i : Nat) :
    childRetirementBound (zeroLinked s u i) .zero = 1796 := by
  rfl

theorem prepared_equal_cap (s u : State) :
    childRetirementBound (equalLinked s u) .equal = 229 := by
  rfl

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem prepared_identifier_copy_cap {s v : State} {i off : Nat} {next : Site}
    (setup : CopySetup s v i off (Discv5.EntrySet.ARM64.piece (enrInput s) 0 32) next) :
    childRetirementBound v .copy = 164 := by
  change 5 * (v.readReg64 .x2).toNat + 4 = 164
  rw [setup.size]
  rfl

theorem prepared_key_copy_cap {s v : State} {i off : Nat} {next : Site}
    (setup : CopySetup s v i off (Discv5.EntrySet.ARM64.piece (enrInput s) 32 33) next) :
    childRetirementBound v .copy = 169 := by
  change 5 * (v.readReg64 .x2).toNat + 4 = 169
  rw [setup.size]
  rfl

theorem prepared_endpoint_copy_cap {s v : State} {i off : Nat} {next : Site}
    (setup : CopySetup s v i off (endpointSpill s) next) :
    childRetirementBound v .copy = 164 := by
  change 5 * (v.readReg64 .x2).toNat + 4 = 164
  rw [setup.size]
  rfl

theorem prepared_record_copy_cap {s v : State} {i off : Nat} {next : Site}
    (entry : Entry s enr) (setup : CopySetup s v i off (recordPayload s) next) :
    childRetirementBound v .copy ≤ 1504 := by
  apply prepared_copy_cap setup
  exact entry.recordBound.2

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem child_event_code_loan {initial s t : State} {kind : Child} {events : List (Observation kind)}
    (entry : Entry initial enr) (children : CheckedChildren) (pc : s.pc = childPC initial.pc kind)
    (ready : ChildEntry s kind) (completed : ChildCompleted s t kind events) :
    ∀ event ∈ events, ∃ r, r ∈ codeRegions initial ∧ r.Contains (childEventPC kind event) := by
  intro event member
  cases kind with
  | endpoint =>
    have grant := (children.endpoint.memorySafety s t events ready completed).1 event member
    have hit := (grant.2.1 0 (by decide)).1
    have hit' : (childCode initial .endpoint).Contains event.pc := by
      simpa [Discv5.ENREndpoint.ARM64.code,childCode,childExtent,pc] using hit
    exact ⟨childCode initial .endpoint,child_code_member initial .endpoint,hit'⟩
  | zero =>
    have grant := (children.zero.memorySafety s t events ready completed).1 event member
    obtain ⟨j,jfit,addr⟩ := (grant.2.1 0 (by decide)).1
    have hit := child_offset_contains entry .zero (n:=j) (by simpa [childExtent] using jfit)
    have hit' : (childCode initial .zero).Contains event.pc := by
      simp only [BitVec.add_zero,pc] at addr
      rw [addr]
      exact hit
    exact ⟨childCode initial .zero,child_code_member initial .zero,hit'⟩
  | copy =>
    have grant := (children.copy.memorySafety s t events ready completed).1 event member
    obtain ⟨j,jfit,addr⟩ := (grant.2.1 0 (by decide)).1
    have hit := child_offset_contains entry .copy (n:=j) (by simpa [childExtent] using jfit)
    have hit' : (childCode initial .copy).Contains event.pc := by
      simp only [BitVec.add_zero,pc] at addr
      rw [addr]
      exact hit
    exact ⟨childCode initial .copy,child_code_member initial .copy,hit'⟩
  | equal =>
    obtain ⟨site,here⟩ := equal_trace_sites completed.1 event member
    have hit := child_offset_contains entry .equal (n:=4*site.val) (by have h := site.isLt; simp [childExtent]; omega)
    have hit' : (childCode initial .equal).Contains event.1 := by rw [here,pc]; exact hit
    exact ⟨childCode initial .equal,child_code_member initial .equal,hit'⟩
  | count =>
    obtain ⟨site,here⟩ := count_trace_sites completed.1 event member
    have hit := child_offset_contains entry .count (n:=4*site.val) (by have h := site.isLt; simp [childExtent]; omega)
    have hit' : (childCode initial .count).Contains event.1 := by rw [here,pc]; exact hit
    exact ⟨childCode initial .count,child_code_member initial .count,hit'⟩
  | find =>
    have grant := (children.find.memorySafety s t events ready completed).1 event member
    have hit := grant.1 0 (by decide)
    simp only [BitVec.add_zero] at hit
    rcases hit with caller | callee
    · have hit' : (childCode initial .find).Contains event.pc := by
        simpa [Discv5.NodeFind.ARM64.callerCode,childCode,childExtent,pc] using caller
      exact ⟨childCode initial .find,child_code_member initial .find,hit'⟩
    · have hit' : (childCode initial .equal).Contains event.pc := by
        simpa [Discv5.NodeFind.ARM64.calleeCode,childCode,childExtent,pc,find_to_equal] using callee
      exact ⟨childCode initial .equal,child_code_member initial .equal,hit'⟩
  | fits =>
    have grant := (children.fits.memorySafety s t events ready completed).1 event member
    rcases grant.1.2 with caller | lan | pref
    · have hit := caller 0 (by decide)
      have hit' : (childCode initial .fits).Contains event.pc := by
        simpa [Discv5.IPFits.ARM64.callerCode,childCode,childExtent,pc] using hit
      exact ⟨childCode initial .fits,child_code_member initial .fits,hit'⟩
    · have hit := lan 0 (by decide)
      have hit' : (lanCode initial).Contains event.pc := by simpa [Discv5.IPFits.ARM64.lanCode,lanCode,pc] using hit
      exact ⟨lanCode initial,by simp [codeRegions],hit'⟩
    · have hit := pref 0 (by decide)
      have hit' : (prefixCode initial).Contains event.pc := by simpa [Discv5.IPFits.ARM64.prefixCode,prefixCode,pc] using hit
      exact ⟨prefixCode initial,by simp [codeRegions],hit'⟩
  | bucket =>
    have grant := (children.bucket.memorySafety s t events ready completed).1 event member
    rcases grant.1 with caller | callee
    · have hit := caller 0 (by decide)
      have hit' : (childCode initial .bucket).Contains event.pc := by
        simpa [Discv5.Bucket.ARM64.callerCode,childCode,childExtent,pc] using hit
      exact ⟨childCode initial .bucket,child_code_member initial .bucket,hit'⟩
    · have hit := callee 0 (by decide)
      have hit' : (logCode initial).Contains event.pc := by simpa [Discv5.Bucket.ARM64.calleeCode,logCode,pc] using hit
      exact ⟨logCode initial,by simp [codeRegions],hit'⟩


end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem Replay.events_in_code_loans {initial s t : State} {events : List Event}
    (entry : Entry initial enr) (children : CheckedChildren)
    (run : Replay initial.pc (continuation initial) s events t) :
    ∀ event ∈ events, ∃ r, r ∈ codeRegions initial ∧ r.Contains (eventPC event) := by
  induction run with
  | done => simp
  | next site live inside pc fetch tail ih =>
    intro event member
    rcases List.mem_cons.mp member with same | later
    · subst event
      refine ⟨callerCode initial,by simp [codeRegions],?_⟩
      have hit := Discv5.Bucket.ARM64.offset_in (entry.textValid (callerCode initial) (by simp [codeRegions]))
        (show 4*site.val < (callerCode initial).size by change 4*site.val<444; have h:=site.isLt; omega)
      simpa [eventPC,observe_pc,pc,sitePC,callerCode] using hit
    · exact ih event later
  | @child s u t events kind observed site bound pc link ready native tail ih =>
    intro event member
    rcases List.mem_append.mp member with first | rest
    · obtain ⟨value,inTrace,rfl⟩ := List.mem_map.mp first
      exact child_event_code_loan entry children pc ready native value inTrace
    · exact ih event rest

theorem completed_events_in_code_loans {s t : State} {events : List Event}
    (entry : Entry s enr) (children : CheckedChildren) (run : Completed s t events) :
    ∀ event ∈ events, ∃ r, r ∈ codeRegions s ∧ r.Contains (eventPC event) :=
  run.1.events_in_code_loans entry children

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- The linked instruction images admit no system, system-register, cache,
or indirect-branch operations, including all nested leaf images. -/
theorem linked_images_local_effects :
    ∀ i ∈ (instructions ++ Discv5.ENREndpoint.ARM64.instructions ++
      Discv5.Model.ByteEqual.ARM64.instructions ++ Discv5.NodeFind.ARM64.instructions ++
      Discv5.IPFits.ARM64.instructions ++ Discv5.Bucket.ARM64.instructions ++
      Discv5.Model.NodeCount.ARM64.instructions ++ Discv5.Zero.ARM64.instructions ++
      Discv5.Copy.ARM64.instructions ++ Discv5.LogDistance.ARM64.instructions ++
      Discv5.IPLAN.ARM64.instructions ++ Discv5.Model.PrefixEqual.ARM64.instructions),
      Discv5.NodeFind.ARM64.hasLocalEffectsOnly i = true := by
  decide +kernel

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- Native steps labeled by the program counter actually retired at each step. -/
inductive PCTrace (p : Program) (stop : State → Prop) : State → List Address → State → Prop where
  | done (s : State) : PCTrace p stop s [] s
  | next {s u t : State} {pcs : List Address} (away : ¬stop s) (step : Step p s u)
      (tail : PCTrace p stop u pcs t) : PCTrace p stop s (s.pc :: pcs) t

theorem PCTrace.append {p : Program} {stop : State → Prop} {s u t : State} {a b : List Address}
    (head : PCTrace p stop s a u) (tail : PCTrace p stop u b t) : PCTrace p stop s (a++b) t := by
  induction head with
  | done => exact tail
  | next away step _ ih => exact .next away step (ih tail)

theorem PCTrace.native {p : Program} {stop : State → Prop} {s t : State} {pcs : List Address}
    (trace : PCTrace p stop s pcs t) : StepsUntil p stop s t := by
  induction trace with
  | done => exact .refl _
  | next away step _ ih => exact .step away step ih

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem copy_replay_pcs {base child stop outer : Address} {s t : State}
    {events : List Discv5.Copy.ARM64.Observation}
    (run : Discv5.Copy.ARM64.Replay child stop s events t)
    (image : ∀ event ∈ events, event.instruction ∈ Discv5.Copy.ARM64.instructions)
    (away : ∀ event ∈ events, event.pc ≠ outer) :
    PCTrace (program base) (fun st => st.pc = outer) s (events.map (fun e => e.pc)) t := by
  induction run with
  | done => exact .done _
  | @next s final i trace running inside fetched tail ih =>
    have valid : i ∈ Discv5.Copy.ARM64.instructions := by
      have h := image (Discv5.Copy.ARM64.observe s i) (by simp)
      simp only [Discv5.Copy.ARM64.observe] at h
      repeat' split at h <;> simp_all
    have fetch : (program base).fetchMem s.mem s.pc = some i := by
      simpa [program, Discv5.Copy.ARM64.program, Program.fetchMem, Program.externAt?,
        Program.hookAtOff?, Program.ofWords] using fetched
    have head : Step (program base) s ((Discv5.Copy.ARM64.program child).evalInst i s) := by
      rw [copy_instruction_handler base child i valid]
      exact .exec running fetch
    have noStop : s.pc ≠ outer := by
      have h := away (Discv5.Copy.ARM64.observe s i) (by simp)
      simp only [Discv5.Copy.ARM64.observe] at h
      repeat' split at h <;> simp_all
    have pcEq : (Discv5.Copy.ARM64.observe s i).pc = s.pc := by
      cases i <;> simp [Discv5.Copy.ARM64.observe] <;> repeat' split <;> rfl
    simp only [List.map_cons,pcEq]
    apply PCTrace.next noStop head
    apply ih
    · intro event member
      exact image event (by simp [member])
    · intro event member
      exact away event (by simp [member])



theorem zero_replay_pcs {base child stop outer : Address} {s t : State}
    {events : List Discv5.Zero.ARM64.Observation}
    (run : Discv5.Zero.ARM64.Replay child stop s events t)
    (image : ∀ event ∈ events, event.instruction ∈ Discv5.Zero.ARM64.instructions)
    (away : ∀ event ∈ events, event.pc ≠ outer) :
    PCTrace (program base) (fun st => st.pc = outer) s (events.map (fun e => e.pc)) t := by
  induction run with
  | done => exact .done _
  | @next s final i trace running inside fetched tail ih =>
    have valid : i ∈ Discv5.Zero.ARM64.instructions := by
      have h := image (Discv5.Zero.ARM64.observe s i) (by simp)
      simp only [Discv5.Zero.ARM64.observe] at h
      repeat' split at h <;> simp_all
    have fetch : (program base).fetchMem s.mem s.pc = some i := by
      simpa [program, Discv5.Zero.ARM64.program, Program.fetchMem, Program.externAt?,
        Program.hookAtOff?, Program.ofWords] using fetched
    have head : Step (program base) s ((Discv5.Zero.ARM64.program child).evalInst i s) := by
      rw [zero_instruction_handler base child i valid]
      exact .exec running fetch
    have noStop : s.pc ≠ outer := by
      have h := away (Discv5.Zero.ARM64.observe s i) (by simp)
      simp only [Discv5.Zero.ARM64.observe] at h
      repeat' split at h <;> simp_all
    have pcEq : (Discv5.Zero.ARM64.observe s i).pc = s.pc := by
      cases i <;> simp [Discv5.Zero.ARM64.observe] <;> repeat' split <;> rfl
    simp only [List.map_cons,pcEq]
    apply PCTrace.next noStop head
    apply ih
    · intro event member
      exact image event (by simp [member])
    · intro event member
      exact away event (by simp [member])




theorem endpoint_replay_pcs {base child stop outer : Address} {s t : State}
    {events : List Discv5.ENREndpoint.ARM64.Observation}
    (run : Discv5.ENREndpoint.ARM64.Replay child stop s events t)
    (image : ∀ event ∈ events, event.instruction ∈ Discv5.ENREndpoint.ARM64.instructions)
    (away : ∀ event ∈ events, event.pc ≠ outer) :
    PCTrace (program base) (fun st => st.pc = outer) s (events.map (fun e => e.pc)) t := by
  induction run with
  | done => exact .done _
  | @next s final i trace running inside fetched tail ih =>
    have valid : i ∈ Discv5.ENREndpoint.ARM64.instructions := by
      have h := image (Discv5.ENREndpoint.ARM64.observe s i) (by simp)
      simp only [Discv5.ENREndpoint.ARM64.observe] at h
      repeat' split at h <;> simp_all
    have fetch : (program base).fetchMem s.mem s.pc = some i := by
      simpa [program, Discv5.ENREndpoint.ARM64.program, Program.fetchMem, Program.externAt?,
        Program.hookAtOff?, Program.ofWords] using fetched
    have head : Step (program base) s ((Discv5.ENREndpoint.ARM64.program child).evalInst i s) := by
      rw [endpoint_instruction_handler base child i valid]
      exact .exec running fetch
    have noStop : s.pc ≠ outer := by
      have h := away (Discv5.ENREndpoint.ARM64.observe s i) (by simp)
      simp only [Discv5.ENREndpoint.ARM64.observe] at h
      repeat' split at h <;> simp_all
    have pcEq : (Discv5.ENREndpoint.ARM64.observe s i).pc = s.pc := by
      cases i <;> simp [Discv5.ENREndpoint.ARM64.observe] <;> repeat' split <;> rfl
    simp only [List.map_cons,pcEq]
    apply PCTrace.next noStop head
    apply ih
    · intro event member
      exact image event (by simp [member])
    · intro event member
      exact away event (by simp [member])




theorem equal_replay_pcs {base child outer : Address} {s t : State}
    {events : List Discv5.Model.ByteEqual.ARM64.Observation}
    (run : Discv5.Model.ByteEqual.ARM64.Replay child s events t)
    (away : ∀ event ∈ events, event.1 ≠ outer) :
    PCTrace (program base) (fun st => st.pc = outer) s (events.map (fun e => e.fst)) t := by
  induction run with
  | done => exact .done _
  | @next current final tail site here live fetch rest ih =>
    have fetch' : (program base).fetchMem current.mem current.pc = some Discv5.Model.ByteEqual.ARM64.instructions[site.val]! := by
      simpa [program, Discv5.Model.ByteEqual.ARM64.program, Program.fetchMem, Program.externAt?,
        Program.hookAtOff?, Program.ofWords] using fetch
    have head : Step (program base) current ((Discv5.Model.ByteEqual.ARM64.program child).evalInst
        Discv5.Model.ByteEqual.ARM64.instructions[site.val]! current) := by
      rw [equal_handler base child site]
      exact .exec live fetch'
    have noStop : current.pc ≠ outer := by
      exact away (Discv5.Model.ByteEqual.ARM64.observe Discv5.Model.ByteEqual.ARM64.instructions[site.val]! current) (by simp)
    change PCTrace (program base) (fun st => st.pc = outer) current (current.pc :: tail.map Prod.fst) final
    apply PCTrace.next noStop head
    apply ih
    intro event member
    exact away event (by simp [member])



theorem count_replay_pcs {base child outer : Address} {s t : State}
    {events : List Discv5.Model.NodeCount.ARM64.Observation}
    (run : Discv5.Model.NodeCount.ARM64.Replay child s events t)
    (away : ∀ event ∈ events, event.1 ≠ outer) :
    PCTrace (program base) (fun st => st.pc = outer) s (events.map (fun e => e.fst)) t := by
  induction run with
  | done => exact .done _
  | @next current final tail site here live fetch rest ih =>
    have fetch' : (program base).fetchMem current.mem current.pc = some Discv5.Model.NodeCount.ARM64.instructions[site.val]! := by
      simpa [program, Discv5.Model.NodeCount.ARM64.program, Program.fetchMem, Program.externAt?,
        Program.hookAtOff?, Program.ofWords] using fetch
    have head : Step (program base) current ((Discv5.Model.NodeCount.ARM64.program child).evalInst
        Discv5.Model.NodeCount.ARM64.instructions[site.val]! current) := by
      rw [count_handler base child site]
      exact .exec live fetch'
    have noStop : current.pc ≠ outer := by
      exact away (Discv5.Model.NodeCount.ARM64.observe Discv5.Model.NodeCount.ARM64.instructions[site.val]! current) (by simp)
    change PCTrace (program base) (fun st => st.pc = outer) current (current.pc :: tail.map Prod.fst) final
    apply PCTrace.next noStop head
    apply ih
    intro event member
    exact away event (by simp [member])



theorem find_replay_pcs {base child stop outer : Address} {s t : State}
    {events : List Discv5.NodeFind.ARM64.Access}
    (run : Discv5.NodeFind.ARM64.Replay child stop s events t)
    (away : ∀ event ∈ events, event.pc ≠ outer) :
    PCTrace (program base) (fun st => st.pc = outer) s (events.map (fun e => e.pc)) t := by
  induction run with
  | done => exact .done _
  | @next current final i trace live inside fetched tail ih =>
    have noStop : current.pc ≠ outer := by
      have h := away (Discv5.NodeFind.ARM64.observe current i) (by simp)
      simp only [Discv5.NodeFind.ARM64.observe, Discv5.Bucket.ARM64.observe] at h
      repeat' split at h <;> simp_all
    have head : Step (program base) current ((Discv5.NodeFind.ARM64.program child).evalInst i current) := by
      apply native_step_transfer (p:=Discv5.NodeFind.ARM64.program child) (q:=program base) (fun _ => rfl) rfl
      exact .exec live fetched
    have pcEq : (Discv5.NodeFind.ARM64.observe current i).pc = current.pc := by
      cases i with
      | ldr w sz signed rt mode => cases w <;> cases sz <;> cases signed <;> rfl
      | _ => simp [Discv5.NodeFind.ARM64.observe, Discv5.Bucket.ARM64.observe] <;> repeat' split <;> rfl
    simp only [List.map_cons,pcEq]
    apply PCTrace.next noStop head
    apply ih
    intro event member
    exact away event (by simp [member])


theorem fits_replay_pcs {base child stop outer : Address} {s t : State}
    {events : List Discv5.IPFits.ARM64.Access}
    (run : Discv5.IPFits.ARM64.NativeReplay child stop s events t)
    (away : ∀ event ∈ events, event.pc ≠ outer) :
    PCTrace (program base) (fun st => st.pc = outer) s (events.map (fun e => e.pc)) t := by
  induction run with
  | done => exact .done _
  | @next current final i trace live inside fetched tail ih =>
    have noStop : current.pc ≠ outer := by
      have h := away (Discv5.IPFits.ARM64.observe current i) (by simp)
      simp only [Discv5.IPFits.ARM64.observe, Discv5.Bucket.ARM64.observe] at h
      repeat' split at h <;> simp_all
    have head : Step (program base) current ((Discv5.IPFits.ARM64.program child).evalInst i current) := by
      apply native_step_transfer (p:=Discv5.IPFits.ARM64.program child) (q:=program base) (fun _ => rfl) rfl
      exact .exec live fetched
    have pcEq : (Discv5.IPFits.ARM64.observe current i).pc = current.pc := by
      cases i with
      | ldr w sz signed rt mode => cases w <;> cases sz <;> cases signed <;> rfl
      | _ => simp [Discv5.IPFits.ARM64.observe, Discv5.Bucket.ARM64.observe] <;> repeat' split <;> rfl
    simp only [List.map_cons,pcEq]
    apply PCTrace.next noStop head
    apply ih
    intro event member
    exact away event (by simp [member])


theorem bucket_replay_pcs {base child stop outer : Address} {s t : State}
    {events : List Discv5.Bucket.ARM64.Access}
    (run : Discv5.Bucket.ARM64.Replay child stop s events t)
    (away : ∀ event ∈ events, event.pc ≠ outer) :
    PCTrace (program base) (fun st => st.pc = outer) s (events.map (fun e => e.pc)) t := by
  induction run with
  | done => exact .done _
  | @next current final i trace live inside fetched tail ih =>
    have noStop : current.pc ≠ outer := by
      have h := away (Discv5.Bucket.ARM64.observe current i) (by simp)
      simp only [Discv5.Bucket.ARM64.observe] at h
      repeat' split at h <;> simp_all
    have head : Step (program base) current ((Discv5.Bucket.ARM64.program child).evalInst i current) := by
      apply native_step_transfer (p:=Discv5.Bucket.ARM64.program child) (q:=program base) (fun _ => rfl) rfl
      exact .exec live fetched
    have pcEq : (Discv5.Bucket.ARM64.observe current i).pc = current.pc := by
      cases i <;> simp [Discv5.Bucket.ARM64.observe] <;> repeat' split <;> rfl
    simp only [List.map_cons,pcEq]
    apply PCTrace.next noStop head
    apply ih
    intro event member
    exact away event (by simp [member])


end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem child_pc_trace {base outer : Address} {s t : State} {kind : Child}
    {events : List (Observation kind)} (children : CheckedChildren)
    (ready : ChildEntry s kind) (completed : ChildCompleted s t kind events)
    (away : ∀ event ∈ events, childEventPC kind event ≠ outer) :
    PCTrace (program base) (fun st => st.pc = outer) s (events.map (childEventPC kind)) t := by
  cases kind with
  | endpoint => exact endpoint_replay_pcs completed.1 ((children.endpoint.effects s t events ready completed).2) away
  | zero => exact zero_replay_pcs completed.1 ((children.zero.effects s t events ready completed).2) away
  | copy => exact copy_replay_pcs completed.1 ((children.copy.effects s t events ready completed).2) away
  | find => exact find_replay_pcs completed.1 away
  | fits => exact fits_replay_pcs completed.1 away
  | bucket => exact bucket_replay_pcs completed.1 away
  | equal => exact equal_replay_pcs completed.1 away
  | count => exact count_replay_pcs completed.1 away

theorem Replay.nativePCTrace {base stop : Address} {s t : State} {events : List Event}
    (children : CheckedChildren) (run : Replay base stop s events t)
    (away : ∀ event ∈ events, eventPC event ≠ stop) :
    PCTrace (program base) (fun st => st.pc = stop) s (events.map eventPC) t := by
  induction run with
  | done => exact .done _
  | @next current final events site live inside pc fetched tail ih =>
    simp only [List.map_cons,eventPC,observe_pc]
    apply PCTrace.next inside (.exec live fetched)
    apply ih
    intro event member
    exact away event (by simp [member])
  | @child s u t events kind observed site bound pc link ready native tail ih =>
    have childAway : ∀ event ∈ observed, childEventPC kind event ≠ stop := by
      intro event member
      exact away (.child kind event) (by simp [member])
    have rest : PCTrace (program base) (fun st => st.pc = stop) u (events.map eventPC) t := by
      apply ih
      intro event member
      exact away event (by simp [member])
    simpa [List.map_append,List.map_map,eventPC] using (child_pc_trace children ready native childAway).append rest

theorem completed_native_pc_trace {s t : State} {events : List Event}
    (entry : Entry s enr) (children : CheckedChildren) (run : Completed s t events) :
    PCTrace (program s.pc) (fun st => st.pc = continuation s) s (events.map eventPC) t :=
  run.1.nativePCTrace children (run.1.events_away entry children)

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem PCTrace.after_prefix {base stop : Address} {s u t : State} {pcs : List Address}
    (trace : PCTrace (program base) (fun st => st.pc = stop) s pcs t) (atStop : t.pc = stop)
    (segment : StepsUntil (program base) (fun st => st.pc = stop) s u) :
    ∃ before after, pcs = before++after ∧ PCTrace (program base) (fun st => st.pc = stop) u after t := by
  induction trace generalizing u with
  | done =>
    cases segment with
    | refl => exact ⟨[],[],rfl,.done _⟩
    | step away => exact (away atStop).elim
  | @next current next final pcs away first tail ih =>
    cases segment with
    | refl => exact ⟨[],current.pc::pcs,rfl,.next away first tail⟩
    | step _ second more =>
      cases step_unique base first second
      obtain ⟨before,after,eq,rest⟩ := ih atStop more
      exact ⟨current.pc::before,after,by simp [eq],rest⟩

theorem native_prefix_code_loan {s u : State} (entry : Entry s enr) (children : CheckedChildren)
    (run : StepsUntil (program s.pc) (fun st => st.pc = continuation s) s u)
    (inside : u.pc ≠ continuation s) :
    ∃ r, r ∈ codeRegions s ∧ r.Contains u.pc := by
  obtain ⟨t,events,executed⟩ := execute entry children
  have trace := completed_native_pc_trace entry children executed.completed
  obtain ⟨before,after,eq,tail⟩ := trace.after_prefix executed.completed.2.1 run
  have occurs : u.pc ∈ events.map eventPC := by
    cases tail with
    | done => exact (inside executed.completed.2.1).elim
    | next => rw [eq]; simp
  obtain ⟨event,member,pc⟩ := List.mem_map.mp occurs
  obtain ⟨region,loan,within⟩ := completed_events_in_code_loans entry children executed.completed event member
  exact ⟨region,loan,pc ▸ within⟩

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem aligned_code_region_span (r : Region) (pc : Address)
    (valid : r.Valid) (baseAligned : r.base.toNat%4=0) (sizeAligned : r.size%4=0)
    (pcAligned : pc.toNat%4=0) (inside : r.Contains pc) :
    ∀ j<4, r.Contains (pc+BitVec.ofNat 64 j) := by
  intro j jfit
  have lower : r.base.toNat ≤ pc.toNat := inside.1
  have upper : pc.toNat+3 < r.base.toNat+r.size := by
    have hi := inside.2
    omega
  have limit : pc.toNat+j < 2^64 := by
    have extent := valid
    change r.base.toNat+r.size≤2^64 at extent
    omega
  have offset : (BitVec.ofNat 64 j).toNat = j := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold Region.Contains
  rw [BitVec.toNat_add,offset,Nat.mod_eq_of_lt limit]
  omega

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem code_regions_aligned {s : State} (entry : Entry s enr) {r : Region}
    (member : r ∈ codeRegions s) : r.base.toNat%4=0 ∧ r.size%4=0 := by
  have own := (entry.ownImage 0).1
  have endpoint := (entry.enrImage 0).1
  have equal := (entry.equalImage 0 (by decide)).1
  have find := (entry.findImage 0).1
  have fits := (entry.fitsImage 0).1
  have bucket := (entry.bucketImage 0).1
  have count := (entry.countImage 0).1
  have zero := (entry.zeroImage 0).1
  have copy := (entry.copyImage 0).1
  have log := (entry.logImage 0).1
  have lan := (entry.lanImage 0).1
  have prefixAlign := (entry.prefixImage 0 (by decide)).1
  simp only [codeRegions, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h | h | h | h | h | h
  all_goals subst r
  all_goals simp_all [callerCode,logCode,lanCode,prefixCode,childCode,childExtent,
    sitePC, Discv5.ENREndpoint.ARM64.sitePC, Discv5.NodeFind.ARM64.sitePC,
    Discv5.IPFits.ARM64.sitePC, Discv5.Model.NodeCount.ARM64.sitePC]

theorem native_prefix_code_loan_span {s u : State} (entry : Entry s enr) (children : CheckedChildren)
    (run : StepsUntil (program s.pc) (fun st => st.pc = continuation s) s u)
    (inside : u.pc ≠ continuation s) :
    ∃ r, r ∈ codeRegions s ∧ ∀ j<4, r.Contains (u.pc+BitVec.ofNat 64 j) := by
  obtain ⟨r,member,within⟩ := native_prefix_code_loan entry children run inside
  have align := code_regions_aligned entry member
  have grant := native_prefix_execute_grant entry children run inside
  exact ⟨r,member,aligned_code_region_span r u.pc (entry.textValid r member) align.1 align.2 grant.2.1 within⟩

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- Every explicit intra-wrapper branch has a positive, word-aligned offset.
Calls and the final indirect return are accounted separately. -/
def forwardBranch (i : Instr) : Bool :=
  match i with
  | .b offset | .bCond _ offset | .cbz _ _ _ offset =>
      decide (0 < offset.toNat ∧ offset.toNat % 4 = 0)
  | _ => true

theorem wrapper_direct_branches_forward : instructions.all forwardBranch = true := by decide

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- The direct branch destination remains in the 111-word wrapper image. -/
def localForwardBranch (index : Nat) (i : Instr) : Bool :=
  match i with
  | .b offset | .bCond _ offset | .cbz _ _ _ offset =>
      decide (0 < offset.toNat ∧ offset.toNat % 4 = 0 ∧ 4*index+offset.toNat < 444)
  | _ => true

theorem wrapper_direct_branches_local :
    (List.range 111).all (fun index => localForwardBranch index instructions[index]!) = true := by decide

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- Wrapper control-flow successors after a call has returned to its link.
The final return has no intra-wrapper successor. -/
def wrapperEdges (index : Nat) : List Nat :=
  match instructions[index]? with
  | some (.b offset) => [index+offset.toNat/4]
  | some (.bCond _ offset) | some (.cbz _ _ _ offset) =>
      [index+1,index+offset.toNat/4]
  | some (.ret _) | none => []
  | _ => [index+1]

theorem wrapper_edges_forward_and_local :
    (List.range 111).all (fun i => (wrapperEdges i).all (fun j => decide (i<j ∧ j<111))) = true := by decide

theorem wrapper_edge_increases (i j : Nat) (within : i<111) (edge : j ∈ wrapperEdges i) :
    i<j ∧ j<111 := by
  have each := List.all_eq_true.mp wrapper_edges_forward_and_local i (List.mem_range.mpr within)
  exact of_decide_eq_true (List.all_eq_true.mp each j edge)

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- A path through the wrapper, with each call summarized by its return link. -/
inductive WrapperPath : Nat → List Nat → Prop where
  | last (i : Nat) : WrapperPath i [i]
  | next {i j : Nat} {tail : List Nat} (edge : j ∈ wrapperEdges i)
      (rest : WrapperPath j tail) : WrapperPath i (i::tail)

theorem WrapperPath.length_bound {i : Nat} {sites : List Nat} (path : WrapperPath i sites)
    (within : i<111) : sites.length ≤ 111-i := by
  induction path with
  | last => simp; omega
  | @next i j tail edge rest ih =>
    have forward := wrapper_edge_increases i j within edge
    have bound := ih forward.2
    simp only [List.length_cons]
    omega

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem WrapperPath.member_lower_bound {i : Nat} {sites : List Nat} (path : WrapperPath i sites)
    (within : i<111) {j : Nat} (member : j ∈ sites) : i≤j := by
  induction path with
  | last =>
    simp only [List.mem_singleton] at member
    omega
  | @next i k tail edge rest ih =>
    have forward := wrapper_edge_increases i k within edge
    simp only [List.mem_cons] at member
    rcases member with eq | tailMember
    · omega
    · have bound := ih forward.2 tailMember
      omega

theorem WrapperPath.no_repeated_sites {i : Nat} {sites : List Nat} (path : WrapperPath i sites)
    (within : i<111) : sites.Nodup := by
  induction path with
  | last => simp
  | @next i j tail edge rest ih =>
    have forward := wrapper_edge_increases i j within edge
    simp only [List.nodup_cons]
    constructor
    · intro member
      have lower := rest.member_lower_bound forward.2 member
      omega
    · exact ih forward.2

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- Conservative site charges include the wrapper instruction and, at each
linked call, that site's maximum prepared child retirement count. -/
def wrapperSiteCharge (i : Nat) : Nat := 1 + match i with
  | 12 => 23 | 18 => 229 | 24 => 105658
  | 35 | 48 => 90264 | 42 => 58 | 53 | 62 => 7523
  | 72 => 1796 | 86 | 94 => 164 | 90 => 169 | 102 => 1504
  | _ => 0

def wrapperRemainingCharge (i : Nat) : Nat :=
  (((List.range 111).drop i).map wrapperSiteCharge).sum

theorem wrapper_charge_edges :
    (List.range 111).all (fun i => (wrapperEdges i).all
      (fun j => decide (wrapperSiteCharge i + wrapperRemainingCharge j ≤ wrapperRemainingCharge i))) = true := by decide

theorem wrapper_charge_at_site :
    (List.range 111).all (fun i => decide (wrapperSiteCharge i ≤ wrapperRemainingCharge i)) = true := by decide

theorem WrapperPath.charge_bound {i : Nat} {sites : List Nat} (path : WrapperPath i sites)
    (within : i<111) : (sites.map wrapperSiteCharge).sum ≤ wrapperRemainingCharge i := by
  induction path with
  | last site =>
    simpa using of_decide_eq_true (List.all_eq_true.mp wrapper_charge_at_site site (List.mem_range.mpr within))
  | @next i j tail edge rest ih =>
    have forward := wrapper_edge_increases i j within edge
    have bound := ih forward.2
    have all := List.all_eq_true.mp wrapper_charge_edges i (List.mem_range.mpr within)
    have step := of_decide_eq_true (List.all_eq_true.mp all j edge)
    simp only [List.map_cons, List.sum_cons]
    omega

theorem wrapper_total_charge : wrapperRemainingCharge 0 = 305450 := by decide

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- All eight checked child completion relations return to the caller link. -/
theorem child_completed_returns_to_link {s t : State} {kind : Child} {events : List (Observation kind)}
    (complete : ChildCompleted s t kind events) : t.pc = s.readReg64 .lr := by
  cases kind with
  | endpoint => exact complete.2.1
  | equal => exact complete.2
  | find => exact complete.2.1
  | fits => exact complete.2
  | bucket => exact complete.2
  | count => exact complete.2
  | zero => exact complete.2.1
  | copy => exact complete.2.1

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem callsite_has_successor {i : Site} {kind : Child} (bound : childAt i = some kind) :
    i.val+1<111 := by
  have notLast : i.val ≠ 110 := by
    intro eq
    simp [childAt,eq] at bound
  have extent := i.isLt
  omega

theorem callsite_return_successor {base : Address} {s t : State} {i : Site} {kind : Child}
    {events : List (Observation kind)} (bound : childAt i = some kind)
    (link : s.readReg64 .lr = sitePC base i+4#64) (complete : ChildCompleted s t kind events) :
    ∃ j : Site, j.val=i.val+1 ∧ j.val ∈ wrapperEdges i.val ∧ t.pc=sitePC base j := by
  let j : Site := ⟨i.val+1,callsite_has_successor bound⟩
  have edge : j.val ∈ wrapperEdges i.val := by
    have checked : ∀ site : Site, (childAt site).isSome = true →
        site.val+1 ∈ wrapperEdges site.val := by decide
    have present : (childAt i).isSome = true := by rw [bound]; rfl
    exact checked i present
  have pc : sitePC base i+4#64=sitePC base j := by
    apply site_edge
    simp only [j]
    rw [Nat.mul_add,BitVec.ofNat_add]
  exact ⟨j,rfl,edge,(child_completed_returns_to_link complete).trans (link.trans pc)⟩

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- The actual ARM branch instruction selects precisely the fall-through or
its encoded PC-relative target. -/
theorem native_b_pc (base : Address) (s : State) (off : Address) :
    ((program base).evalInst (.b off) s).pc = s.pc+off := rfl

theorem native_bcond_pc (base : Address) (s : State) (cond : CondCode) (off : Address) :
    ((program base).evalInst (.bCond cond off) s).pc = s.pc+4#64 ∨
    ((program base).evalInst (.bCond cond off) s).pc = s.pc+off := by
  change (if ConditionHolds cond s.pstate then s.setPC (s.pc+off) else s.advancePC).pc = s.pc+4#64 ∨
    (if ConditionHolds cond s.pstate then s.setPC (s.pc+off) else s.advancePC).pc = s.pc+off
  split <;> simp_all [State.setPC,State.advancePC]

theorem native_cbz_pc (base : Address) (s : State) (width : RegWidth) (neg : Bool) (reg : Reg) (off : Address) :
    ((program base).evalInst (.cbz width neg reg off) s).pc = s.pc+4#64 ∨
    ((program base).evalInst (.cbz width neg reg off) s).pc = s.pc+off := by
  change (if (if neg then (s.readReg width reg == 0#64) != true else s.readReg width reg == 0#64)
    then s.setPC (s.pc+off) else s.advancePC).pc = s.pc+4#64 ∨
    (if (if neg then (s.readReg width reg == 0#64) != true else s.readReg width reg == 0#64)
    then s.setPC (s.pc+off) else s.advancePC).pc = s.pc+off
  cases neg <;> by_cases h : s.readReg width reg = 0#64 <;>
    simp [h,State.setPC,State.advancePC]

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

def wrapperRelativeEdges (i : Site) : List Address :=
  (wrapperEdges i.val).map (fun j => BitVec.ofNat 64 (4*j))

def wrapperBranchEncodings (i : Site) : Prop :=
  let here := BitVec.ofNat 64 (4*i.val)
  match instructions[i.val]! with
  | .b off => here+off ∈ wrapperRelativeEdges i
  | .bCond _ off | .cbz _ _ _ off =>
      here+4#64 ∈ wrapperRelativeEdges i ∧ here+off ∈ wrapperRelativeEdges i
  | _ => True

instance (i : Site) : Decidable (wrapperBranchEncodings i) := by
  unfold wrapperBranchEncodings
  split <;> infer_instance

theorem wrapper_branch_encodings : ∀ i : Site, wrapperBranchEncodings i := by decide

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem relative_edge_pc {base off : Address} {i : Site}
    (member : BitVec.ofNat 64 (4*i.val)+off ∈ wrapperRelativeEdges i) :
    ∃ j : Site, j.val ∈ wrapperEdges i.val ∧ sitePC base i+off = sitePC base j := by
  obtain ⟨n,edge,eq⟩ := List.mem_map.mp member
  have bounds := wrapper_edge_increases i.val n i.isLt edge
  let j : Site := ⟨n,bounds.2⟩
  exact ⟨j,edge,site_edge base i j off eq.symm⟩

theorem native_unconditional_branch_edge {base : Address} {s : State} {i : Site} {off : Address}
    (pc : s.pc = sitePC base i) (code : instructions[i.val]! = .b off) :
    ∃ j : Site, j.val ∈ wrapperEdges i.val ∧
      ((program base).evalInst instructions[i.val]! s).pc = sitePC base j := by
  have encoded := wrapper_branch_encodings i
  simp only [wrapperBranchEncodings,code] at encoded
  obtain ⟨j,edge,target⟩ := relative_edge_pc (base:=base) encoded
  refine ⟨j,edge,?_⟩
  rw [code,native_b_pc,pc,target]

theorem native_conditional_branch_edge {base : Address} {s : State} {i : Site} {off : Address} {cond : CondCode}
    (pc : s.pc = sitePC base i) (code : instructions[i.val]! = .bCond cond off) :
    ∃ j : Site, j.val ∈ wrapperEdges i.val ∧
      ((program base).evalInst instructions[i.val]! s).pc = sitePC base j := by
  have encoded := wrapper_branch_encodings i
  simp only [wrapperBranchEncodings,code] at encoded
  obtain ⟨j,edge,target⟩ := relative_edge_pc (base:=base) encoded.1
  obtain ⟨k,taken,destination⟩ := relative_edge_pc (base:=base) encoded.2
  rcases native_bcond_pc base s cond off with fall | jump
  · exact ⟨j,edge,by rw [code,fall,pc,target]⟩
  · exact ⟨k,taken,by rw [code,jump,pc,destination]⟩

theorem native_cbz_branch_edge {base : Address} {s : State} {i : Site} {off : Address}
    {width : RegWidth} {neg : Bool} {reg : Reg}
    (pc : s.pc = sitePC base i) (code : instructions[i.val]! = .cbz width neg reg off) :
    ∃ j : Site, j.val ∈ wrapperEdges i.val ∧
      ((program base).evalInst instructions[i.val]! s).pc = sitePC base j := by
  have encoded := wrapper_branch_encodings i
  simp only [wrapperBranchEncodings,code] at encoded
  obtain ⟨j,edge,target⟩ := relative_edge_pc (base:=base) encoded.1
  obtain ⟨k,taken,destination⟩ := relative_edge_pc (base:=base) encoded.2
  rcases native_cbz_pc base s width neg reg off with fall | jump
  · exact ⟨j,edge,by rw [code,fall,pc,target]⟩
  · exact ⟨k,taken,by rw [code,jump,pc,destination]⟩

end Discv5.NodeAdd.ARM64


namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

set_option linter.unusedSimpArgs false

/-- Arithmetic and register moves advance the actual native PC by one word. -/
theorem native_add_imm_pc (base : Address) (s : State) (w : Width) (op : AddSubOp)
    (rd rn : Reg) (imm : BitVec 12) (shift : Bool) :
    ((program base).evalInst (.addSubImm w op rd rn imm shift) s).pc = s.pc+4#64 := by
  simp [program,Program.evalInst,execInstWithSvc,execAddSubImm,State.advancePC,State.setPC,
    State.writeReg,State.writeReg64,State.setPState]
  split <;> rfl

theorem native_add_shift_pc (base : Address) (s : State) (w : Width) (op : AddSubOp)
    (rd rn rm : Reg) (shift : ShiftType) (amount : Nat) :
    ((program base).evalInst (.addSubShift w op rd rn rm shift amount) s).pc = s.pc+4#64 := by
  simp [program,Program.evalInst,execInstWithSvc,execAddSubShift,State.advancePC,State.setPC,
    State.writeReg,State.writeReg64,State.setPState]
  split <;> rfl

theorem native_move_wide_pc (base : Address) (s : State) (w : Width) (op : MoveWideOp)
    (rd : Reg) (imm : BitVec 16) (hw : Nat) :
    ((program base).evalInst (.moveWide w op rd imm hw) s).pc = s.pc+4#64 := by
  simp [program,Program.evalInst,execInstWithSvc,execMoveWide,State.advancePC,State.setPC,
    State.writeReg,State.writeReg64]

theorem native_logical_shift_pc (base : Address) (s : State) (w : Width) (op : LogicalOp)
    (rd rn rm : Reg) (shift : ShiftType) (amount : Nat) :
    ((program base).evalInst (.logicalShift w op rd rn rm shift amount) s).pc = s.pc+4#64 := by
  simp [program,Program.evalInst,execInstWithSvc,execLogicalShift,State.advancePC,State.setPC,
    State.writeReg,State.writeReg64,State.setPState]
  split <;> rfl

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option linter.unusedSimpArgs false

theorem native_ldr_pc (base : Address) (s : State) (w : Width) (size : MemWidth)
    (signed : Bool) (rt : Reg) (mode : AddrMode)
    (live : ((program base).evalInst (.ldr w size signed rt mode) s).status = .Running) :
    ((program base).evalInst (.ldr w size signed rt mode) s).pc = s.pc+4#64 := by
  simp only [Program.evalInst,execInstWithSvc,execLdr] at live ⊢
  repeat' (split at * <;> try simp_all [State.setStatus,State.advancePC,State.writeReg,State.writeReg64])
  all_goals simp_all [State.setStatus,State.advancePC,State.writeReg,State.writeReg64]

theorem native_str_pc (base : Address) (s : State) (size : MemWidth) (rt : Reg) (mode : AddrMode)
    (live : ((program base).evalInst (.str size rt mode) s).status = .Running) :
    ((program base).evalInst (.str size rt mode) s).pc = s.pc+4#64 := by
  simp only [Program.evalInst,execInstWithSvc,execStr] at live ⊢
  repeat' (split at * <;> try simp_all [State.setStatus,State.advancePC,State.setMem,State.writeReg64])
  all_goals simp_all [State.setStatus,State.advancePC,State.setMem,State.writeReg64]

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option linter.unusedSimpArgs false

theorem native_ldp_pc (base : Address) (s : State)
    (rt1 rt2 : Reg) (mode : AddrMode)
    (live : ((program base).evalInst (.ldp .W64 false rt1 rt2 mode) s).status = .Running) :
    ((program base).evalInst (.ldp .W64 false rt1 rt2 mode) s).pc = s.pc+4#64 := by
  simp only [Program.evalInst,execInstWithSvc,execLdp] at live ⊢
  repeat' (split at * <;> try simp_all [State.setStatus,State.advancePC,State.writeReg,State.writeReg64])
  all_goals simp_all [State.setStatus,State.advancePC,State.writeReg,State.writeReg64]

theorem native_stp_pc (base : Address) (s : State) (rt1 rt2 : Reg) (mode : AddrMode)
    (live : ((program base).evalInst (.stp .W64 rt1 rt2 mode) s).status = .Running) :
    ((program base).evalInst (.stp .W64 rt1 rt2 mode) s).pc = s.pc+4#64 := by
  simp only [Program.evalInst,execInstWithSvc,execStp] at live ⊢
  repeat' (split at * <;> try simp_all [State.setStatus,State.advancePC,State.setMem,State.writeReg64])
  all_goals simp_all [State.setStatus,State.advancePC,State.setMem,State.writeReg64]

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

def ordinaryWrapperInstruction : Instr → Bool
  | .ldr .. | .str .. | .ldp .W64 false .. | .stp .W64 ..
  | .addSubImm .. | .addSubShift .. | .moveWide .. | .logicalShift .. => true
  | _ => false

theorem native_ordinary_pc (base : Address) (s : State) (i : Instr)
    (ordinary : ordinaryWrapperInstruction i = true)
    (live : ((program base).evalInst i s).status = .Running) :
    ((program base).evalInst i s).pc = s.pc+4#64 := by
  cases i with
  | ldr w size signed rt mode => exact native_ldr_pc base s w size signed rt mode live
  | str size rt mode => exact native_str_pc base s size rt mode live
  | ldp w signed rt1 rt2 mode =>
    cases w <;> cases signed <;> simp_all [ordinaryWrapperInstruction,native_ldp_pc]
  | stp w rt1 rt2 mode =>
    cases w <;> simp_all [ordinaryWrapperInstruction,native_stp_pc]
  | addSubImm w op rd rn imm shift => exact native_add_imm_pc base s w op rd rn imm shift
  | addSubShift w op rd rn rm shift amount => exact native_add_shift_pc base s w op rd rn rm shift amount
  | moveWide w op rd imm hw => exact native_move_wide_pc base s w op rd imm hw
  | logicalShift w op rd rn rm shift amount => exact native_logical_shift_pc base s w op rd rn rm shift amount
  | _ => simp [ordinaryWrapperInstruction] at ordinary

theorem wrapper_ordinary_fallthrough : ∀ i : Site,
    ordinaryWrapperInstruction instructions[i.val]! = true →
      BitVec.ofNat 64 (4*i.val)+4#64 ∈ wrapperRelativeEdges i := by decide

theorem native_ordinary_edge {base : Address} {s : State} {i : Site}
    (pc : s.pc = sitePC base i) (ordinary : ordinaryWrapperInstruction instructions[i.val]! = true)
    (live : ((program base).evalInst instructions[i.val]! s).status = .Running) :
    ∃ j : Site, j.val ∈ wrapperEdges i.val ∧
      ((program base).evalInst instructions[i.val]! s).pc = sitePC base j := by
  obtain ⟨j,edge,target⟩ := relative_edge_pc (base:=base) (wrapper_ordinary_fallthrough i ordinary)
  refine ⟨j,edge,?_⟩
  rw [native_ordinary_pc base s _ ordinary live,pc,target]

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

def branchOrOrdinary (i : Instr) : Bool :=
  match i with
  | .b .. | .bCond .. | .cbz .. => true
  | _ => ordinaryWrapperInstruction i

theorem wrapper_noncall_classification : ∀ i : Site,
    childAt i = none → i.val ≠ 110 → branchOrOrdinary instructions[i.val]! = true := by decide

theorem native_noncall_successor {base : Address} {s : State} {i : Site}
    (pc : s.pc = sitePC base i) (noncall : childAt i = none) (nonreturn : i.val ≠ 110)
    (live : ((program base).evalInst instructions[i.val]! s).status = .Running) :
    ∃ j : Site, j.val ∈ wrapperEdges i.val ∧
      ((program base).evalInst instructions[i.val]! s).pc = sitePC base j := by
  have classified := wrapper_noncall_classification i noncall nonreturn
  cases code : instructions[i.val]! with
  | b off => simpa only [code] using native_unconditional_branch_edge pc code
  | bCond cond off => simpa only [code] using native_conditional_branch_edge pc code
  | cbz width neg reg off => simpa only [code] using native_cbz_branch_edge pc code
  | _ =>
    have ordinary : ordinaryWrapperInstruction instructions[i.val]! = true := by
      simpa only [code,branchOrOrdinary] using classified
    simpa only [code] using native_ordinary_edge pc ordinary live

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

def wrapperCallEncoding (i : Site) : Prop :=
  match childAt i, instructions[i.val]! with
  | some kind, .bl off => BitVec.ofNat 64 (4*i.val)+off = -childOffset kind
  | none, _ => True
  | _, _ => False

instance (i : Site) : Decidable (wrapperCallEncoding i) := by
  unfold wrapperCallEncoding
  split <;> infer_instance

theorem wrapper_call_encodings : ∀ i : Site, wrapperCallEncoding i := by decide

theorem native_call_enters_linked_child {base : Address} {s : State} {i : Site} {kind : Child}
    (pc : s.pc = sitePC base i) (bound : childAt i = some kind) :
    let next := (program base).evalInst instructions[i.val]! s
    next.pc = childPC base kind ∧ next.readReg64 .lr = sitePC base i+4#64 := by
  have encoding := wrapper_call_encodings i
  simp only [wrapperCallEncoding,bound] at encoding
  cases code : instructions[i.val]! with
  | bl off =>
    simp only [code] at encoding ⊢
    change ((s.writeReg64 .lr (s.pc+4#64)).setPC (s.pc+off)).pc = childPC base kind ∧
      ((s.writeReg64 .lr (s.pc+4#64)).setPC (s.pc+off)).readReg64 .lr = sitePC base i+4#64
    constructor
    · simp only [State.setPC]
      rw [pc,sitePC,BitVec.add_assoc,encoding,childPC,BitVec.sub_eq_add_neg]
    · simp [State.setPC,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,pc]
  | _ => simp [code] at encoding

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem child_entry_running {s : State} {kind : Child} (ready : ChildEntry s kind) :
    s.status = .Running := by
  cases kind with
  | endpoint => exact ready.status
  | equal => exact ready.running
  | find => exact ready.running
  | fits => exact ready.running
  | bucket => exact ready.running
  | count => exact ready.live
  | zero => exact ready.cursor.live.running
  | copy => exact ready.cursor.live.running

theorem Replay.starts_running {base stop : Address} {s t : State} {events : List Event}
    (run : Replay base stop s events t) (endLive : t.status = .Running) : s.status = .Running := by
  cases run with
  | done => exact endLive
  | next _ live => exact live
  | child _ _ _ _ ready => exact child_entry_running ready

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem endpoint_site_charge : ∀ i : Site, childAt i = some .endpoint →
    1+23 ≤ wrapperSiteCharge i.val := by decide

theorem find_site_charge : ∀ i : Site, childAt i = some .find →
    1+105658 ≤ wrapperSiteCharge i.val := by decide

theorem fits_site_charge : ∀ i : Site, childAt i = some .fits →
    1+90264 ≤ wrapperSiteCharge i.val := by decide

theorem bucket_site_charge : ∀ i : Site, childAt i = some .bucket →
    1+58 ≤ wrapperSiteCharge i.val := by decide

theorem count_site_charge : ∀ i : Site, childAt i = some .count →
    1+7523 ≤ wrapperSiteCharge i.val := by decide

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem fixed_child_charge {s : State} {i : Site} {kind : Child}
    (bound : childAt i = some kind)
    (fixed : kind = .endpoint ∨ kind = .find ∨ kind = .fits ∨ kind = .bucket ∨ kind = .count) :
    1+childRetirementBound s kind ≤ wrapperSiteCharge i.val := by
  cases kind with
  | endpoint => exact endpoint_site_charge i bound
  | find => exact find_site_charge i bound
  | fits => exact fits_site_charge i bound
  | bucket => exact bucket_site_charge i bound
  | count => exact count_site_charge i bound
  | equal => cases fixed <;> contradiction
  | zero => cases fixed <;> contradiction
  | copy => cases fixed <;> contradiction

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem prepared_equal_site_charge (s u : State) :
    1+childRetirementBound (equalLinked s u) .equal ≤ wrapperSiteCharge 18 := by
  rw [prepared_equal_cap]
  decide

theorem prepared_zero_site_charge (s u : State) (i : Nat) :
    1+childRetirementBound (zeroLinked s u i) .zero ≤ wrapperSiteCharge 72 := by
  rw [prepared_zero_cap]
  decide

theorem prepared_identifier_site_charge {s v : State} {i off : Nat} {next : Site}
    (setup : CopySetup s v i off (Discv5.EntrySet.ARM64.piece (enrInput s) 0 32) next) :
    1+childRetirementBound v .copy ≤ wrapperSiteCharge 86 := by
  rw [prepared_identifier_copy_cap setup]
  decide

theorem prepared_key_site_charge {s v : State} {i off : Nat} {next : Site}
    (setup : CopySetup s v i off (Discv5.EntrySet.ARM64.piece (enrInput s) 32 33) next) :
    1+childRetirementBound v .copy ≤ wrapperSiteCharge 90 := by
  rw [prepared_key_copy_cap setup]
  decide

theorem prepared_endpoint_site_charge {s v : State} {i off : Nat} {next : Site}
    (setup : CopySetup s v i off (endpointSpill s) next) :
    1+childRetirementBound v .copy ≤ wrapperSiteCharge 94 := by
  rw [prepared_endpoint_copy_cap setup]
  decide

theorem prepared_record_site_charge {s v : State} {i off : Nat} {next : Site}
    (entry : Entry s enr) (setup : CopySetup s v i off (recordPayload s) next) :
    1+childRetirementBound v .copy ≤ wrapperSiteCharge 102 := by
  have bound := prepared_record_copy_cap entry setup
  change 1+childRetirementBound v .copy ≤ 1505
  omega

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- Once the native replay is matched to its charged wrapper path, every
actual retirement prefix fits the explicit all-thirteen-site budget. -/
theorem native_prefix_budget_of_accounting {s t : State} {events : List Event}
    {budget : Nat} {sites : List Nat}
    (entry : Entry s enr) (children : CheckedChildren) (complete : Completed s t events)
    (accounted : BudgetedReplay s.pc (continuation s) s events budget t)
    (path : WrapperPath 0 sites) (charge : budget ≤ (sites.map wrapperSiteCharge).sum)
    {n : Nat} {u : State}
    (segment : RetiresUntil (program s.pc) (fun st => st.pc = continuation s) n s u) :
    n ≤ 305450 := by
  have traceBound := accounted.trace_length children
  have prefixBound := native_prefix_budget_from_trace entry children complete n u segment
  have pathBound := path.charge_bound (by decide)
  rw [wrapper_total_charge] at pathBound
  omega

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- The sole wrapper return is the final instruction of the loaded image. -/
theorem wrapper_return_site : ∀ i : Site,
    (instructions[i.val]! = .ret .lr) ↔ i.val = 110 := by decide

/-- All 13 call sites are before the final return. -/
theorem wrapper_call_before_return : ∀ i : Site,
    (childAt i).isSome = true → i.val < 110 := by decide

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

def wrapperCallIndex (i : Nat) : Bool :=
  [12,18,24,35,42,48,53,62,72,86,90,94,102].contains i

theorem wrapper_call_predecessors :
    (List.range 111).all (fun before => (wrapperEdges before).all (fun after =>
      if wrapperCallIndex after then decide (after=before+1) else true)) = true := by decide

theorem wrapper_call_unique_predecessor {before after : Nat} (within : before<111)
    (edge : after ∈ wrapperEdges before) (call : wrapperCallIndex after = true) : after=before+1 := by
  have each := List.all_eq_true.mp wrapper_call_predecessors before (List.mem_range.mpr within)
  have result := List.all_eq_true.mp each after edge
  simp only [call,if_true] at result
  exact of_decide_eq_true result

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- The immediate predecessor instructions establish the fixed byte counts
for equality, slot zeroing, and the three fixed-size copy calls. -/
theorem fixed_size_predecessor_instructions (base : Address) (s : State) :
    ((program base).evalInst instructions[17]! s).readReg64 .x2 = 32#64 ∧
    ((program base).evalInst instructions[71]! s).readReg64 .x1 = 448#64 ∧
    ((program base).evalInst instructions[85]! s).readReg64 .x2 = 32#64 ∧
    ((program base).evalInst instructions[89]! s).readReg64 .x2 = 33#64 ∧
    ((program base).evalInst instructions[93]! s).readReg64 .x2 = 32#64 := by
  simp [instructions,Program.evalInst,execInstWithSvc,execMoveWide,State.advancePC,
    State.writeReg,State.writeReg64,State.readReg64,RegFile.read,RegFile.write]

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem native_bl_preserves_argument (base : Address) (s : State) (off : Address) (reg : BitVec 5)
    (distinct : reg ≠ 30#5) :
    ((program base).evalInst (.bl off) s).readReg64 (.gpr reg) = s.readReg64 (.gpr reg) := by
  simp [Program.evalInst,execInstWithSvc,State.setPC,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write,distinct]

theorem fixed_size_call_entry_arguments (base : Address) (s : State) :
    ((program base).evalInst instructions[18]! ((program base).evalInst instructions[17]! s)).readReg64 .x2 = 32#64 ∧
    ((program base).evalInst instructions[72]! ((program base).evalInst instructions[71]! s)).readReg64 .x1 = 448#64 ∧
    ((program base).evalInst instructions[86]! ((program base).evalInst instructions[85]! s)).readReg64 .x2 = 32#64 ∧
    ((program base).evalInst instructions[90]! ((program base).evalInst instructions[89]! s)).readReg64 .x2 = 33#64 ∧
    ((program base).evalInst instructions[94]! ((program base).evalInst instructions[93]! s)).readReg64 .x2 = 32#64 := by
  have h := fixed_size_predecessor_instructions base s
  simpa only [instructions,native_bl_preserves_argument _ _ _ 2#5 (by decide),
    native_bl_preserves_argument _ _ _ 1#5 (by decide)] using h

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem fixed_size_call_entry_caps (base : Address) (s : State) :
    childRetirementBound ((program base).evalInst instructions[18]! ((program base).evalInst instructions[17]! s)) .equal = 229 ∧
    childRetirementBound ((program base).evalInst instructions[72]! ((program base).evalInst instructions[71]! s)) .zero = 1796 ∧
    childRetirementBound ((program base).evalInst instructions[86]! ((program base).evalInst instructions[85]! s)) .copy = 164 ∧
    childRetirementBound ((program base).evalInst instructions[90]! ((program base).evalInst instructions[89]! s)) .copy = 169 ∧
    childRetirementBound ((program base).evalInst instructions[94]! ((program base).evalInst instructions[93]! s)) .copy = 164 := by
  obtain ⟨eq,z,id,key,ep⟩ := fixed_size_call_entry_arguments base s
  constructor
  · change 7 * (((program base).evalInst instructions[18]! ((program base).evalInst instructions[17]! s)).readReg64 .x2).toNat + 5 = 229
    rw [eq]
    decide
  constructor
  · change 4 * (((program base).evalInst instructions[72]! ((program base).evalInst instructions[71]! s)).readReg64 .x1).toNat + 4 = 1796
    rw [z]
    decide
  constructor
  · change 5 * (((program base).evalInst instructions[86]! ((program base).evalInst instructions[85]! s)).readReg64 .x2).toNat + 4 = 164
    rw [id]
    decide
  constructor
  · change 5 * (((program base).evalInst instructions[90]! ((program base).evalInst instructions[89]! s)).readReg64 .x2).toNat + 4 = 169
    rw [key]
    decide
  · change 5 * (((program base).evalInst instructions[94]! ((program base).evalInst instructions[93]! s)).readReg64 .x2).toNat + 4 = 164
    rw [ep]
    decide

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- The actual record-copy suffix exposes its reached child entry and proves
its size-dependent retirement charge from the checked record bound. -/
theorem payload_call_entry_bound {s u : State} {i : Nat} (entry : Entry s enr)
    (children : CheckedChildren) (fit : i<442) (phase : PayloadPhase s u i) :
    ∃ t events v head tail,
      Replay s.pc (continuation s) u events t ∧ CopyPhase s t 103 i ∧
      t.mem = u.mem.writeBytes (slotAddress (view s) i+144#64)
        (Discv5.Copy.ARM64.readBytes u.mem (payloadBase s) (recordLength s)) ∧
      events = head++tail ∧ Replay s.pc (continuation s) u head v ∧
      Replay s.pc (continuation s) v tail t ∧
      CopySetup s v i 144 (recordPayload s) 103 ∧ childRetirementBound v .copy ≤ 1504 := by
  obtain ⟨t,events,run,next,memory,v,head,tail,traceEq,prefixRun,suffix,setup⟩ :=
    copy_payload_prepared entry children fit phase
  exact ⟨t,events,v,head,tail,run,next,memory,traceEq,prefixRun,suffix,setup,prepared_record_copy_cap entry setup⟩

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- The complete commit suffix retains the exact linked record-copy point,
its replay decomposition, and its bounded child retirement charge. -/
theorem commit_record_entry_bound {s u : State} {i : Nat} (entry : Entry s enr)
    (children : CheckedChildren) (fit : i<442) (phase : CopyPhase s u 83 i) :
    ∃ t events v head tail,
      Replay s.pc (continuation s) u events t ∧ t.pc=continuation s ∧ t.status=.Running ∧
      t.readReg64 .x0=slotAddress (view s) i ∧ t.mem=writeRecord s enr i u.mem ∧ CommitFrame s i t.mem ∧
      t.sp=s.sp ∧ (∀ r : BitVec 5, 19≤r.toNat → r.toNat≤30 → t.readReg64 (.gpr r)=s.readReg64 (.gpr r)) ∧
      events=head++tail ∧ Replay s.pc (continuation s) u head v ∧
      Replay s.pc (continuation s) v tail t ∧ CopySetup s v i 144 (recordPayload s) 103 ∧
      childRetirementBound v .copy ≤ 1504 := by
  obtain ⟨t,events,run,pc,live,value,memory,frame,sp,abi,v,head,tail,split,first,last,setup⟩ :=
    commit_record_prepared entry children fit phase
  exact ⟨t,events,v,head,tail,run,pc,live,value,memory,frame,sp,abi,split,first,last,setup,
    prepared_record_copy_cap entry setup⟩

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- A materializing decision identifies the slot whose original record is copied. -/
def MaterializingDecision (s : State) (enr : EthLib.Networking.Enr.Enr) (i : Nat) : Prop :=
  (∃ endpoint, reference (view s) (decodedRecord s enr) = .refresh i endpoint) ∨
  (∃ marker bucket endpoint, reference (view s) (decodedRecord s enr) = .install i marker bucket endpoint)

/-- For every completed wrapper replay, the original-record copy's entry is
actually reached and its checked retirement cap is at most 1,504. -/
theorem completed_record_call_bound {s t : State} {events : List Event} {i : Nat}
    (entry : Entry s enr) (children : CheckedChildren) (complete : Completed s t events)
    (decision : MaterializingDecision s enr i) :
    ∃ v head tail, events=head++tail ∧ Replay s.pc (continuation s) s head v ∧
      Replay s.pc (continuation s) v tail t ∧ CopySetup s v i 144 (recordPayload s) 103 ∧
      childRetirementBound v .copy ≤ 1504 := by
  obtain ⟨expected,trace,executed,refresh,install⟩ := execute_prepared entry children
  obtain ⟨same,traceEq⟩ := Replay.unique entry children executed.completed.1 executed.completed.2.1
    complete.1 complete.2.1
  subst t
  subst events
  have witness : ∃ v head tail, trace=head++tail ∧ Replay s.pc (continuation s) s head v ∧
      Replay s.pc (continuation s) v tail expected ∧ CopySetup s v i 144 (recordPayload s) 103 := by
    rcases decision with ⟨endpoint,eq⟩ | ⟨marker,bucket,endpoint,eq⟩
    · exact refresh i endpoint eq
    · exact install i marker bucket endpoint eq
  obtain ⟨v,head,tail,split,first,last,setup⟩ := witness
  exact ⟨v,head,tail,split,first,last,setup,prepared_record_copy_cap entry setup⟩

/-- The bound is attached to the actual first native return, not merely to a
separately chosen reference execution. -/
theorem native_record_call_bound {s u : State} {i : Nat}
    (entry : Entry s enr) (children : CheckedChildren)
    (run : StepsUntil (program s.pc) (fun st => st.pc = continuation s) s u)
    (returned : u.pc = continuation s) (decision : MaterializingDecision s enr i) :
    ∃ events v head tail, events=head++tail ∧ Replay s.pc (continuation s) s head v ∧
      Replay s.pc (continuation s) v tail u ∧ CopySetup s v i 144 (recordPayload s) 103 ∧
      childRetirementBound v .copy ≤ 1504 := by
  obtain ⟨events,executed⟩ := native_first_return_spec entry children run returned
  obtain ⟨v,head,tail,split,first,last,setup,bound⟩ :=
    completed_record_call_bound entry children executed.completed decision
  exact ⟨events,v,head,tail,split,first,last,setup,bound⟩

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- A completed suffix starting at the prepared record-copy entry begins with
the actual linked site 102 child, whose complete trace fits its call cap. -/
theorem record_copy_suffix_is_linked {s v t : State} {i : Nat} {tail : List Event}
    (entry : Entry s enr) (children : CheckedChildren)
    (setup : CopySetup s v i 144 (recordPayload s) 103)
    (suffix : Replay s.pc (continuation s) v tail t) (returned : t.pc=continuation s) :
    ∃ (w : State) (observed : List (Observation .copy)) (rest : List Event),
      tail=observed.map (Event.child .copy)++rest ∧
      ChildEntry v .copy ∧ ChildCompleted v w .copy observed ∧ Replay s.pc (continuation s) w rest t ∧
      observed.length ≤ 1504 := by
  cases suffix with
  | done => exact (child_not_return entry .copy (setup.pc.symm.trans returned)).elim
  | next site live inside pc fetch rest =>
    exact (child_not_caller entry .copy site (setup.pc.symm.trans pc)).elim
  | @child v w t rest kind observed site bound pc link ready native following =>
    have expected : sitePC s.pc 102+4#64=sitePC s.pc 103 :=
      site_edge s.pc 102 103 4#64 (by decide)
    have eqpc : sitePC s.pc site=sitePC s.pc 102 := by
      have h := congrArg (fun x : Address => x-4#64) (link.symm.trans (setup.link.trans expected.symm))
      simpa using h
    have eqsite : site=102 := sitePC_injective entry eqpc
    subst site
    have eqkind : kind = .copy := Option.some.inj (bound.symm.trans (by rfl))
    subst kind
    have length := child_retirement_bound children ready native
    have cap := prepared_record_copy_cap entry setup
    exact ⟨w,observed,rest,rfl,ready,native,following,Nat.le_trans length cap⟩

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- A materializing native execution contains the real linked record-copy
trace, bounded by the record-dependent child contract. -/
theorem native_record_call_trace {s u : State} {i : Nat}
    (entry : Entry s enr) (children : CheckedChildren)
    (run : StepsUntil (program s.pc) (fun st => st.pc = continuation s) s u)
    (returned : u.pc = continuation s) (decision : MaterializingDecision s enr i) :
    ∃ (v w : State) (head : List Event) (observed : List (Observation .copy)) (rest : List Event),
      Replay s.pc (continuation s) s head v ∧ CopySetup s v i 144 (recordPayload s) 103 ∧
      ChildEntry v .copy ∧ ChildCompleted v w .copy observed ∧ Replay s.pc (continuation s) w rest u ∧
      Completed s u (head ++ observed.map (Event.child .copy) ++ rest) ∧ observed.length ≤ 1504 := by
  obtain ⟨events,v,head,tail,split,first,last,setup,bound⟩ :=
    native_record_call_bound entry children run returned decision
  obtain ⟨w,observed,rest,tailEq,ready,child,following,length⟩ :=
    record_copy_suffix_is_linked entry children setup last returned
  obtain ⟨_,executed⟩ := native_first_return_spec entry children run returned
  have completed : Completed s u events := by
    rw [split]
    exact ⟨first.append last,returned,executed.completed.2.2⟩
  refine ⟨v,w,head,observed,rest,first,setup,ready,child,following,?_,length⟩
  simpa [split,tailEq,List.append_assoc] using completed

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- The bounded record-copy observations correspond one-for-one to actual
retirements in the parent's linked native program. -/
theorem native_record_child_retirements {s u : State} {i : Nat}
    (entry : Entry s enr) (children : CheckedChildren)
    (run : StepsUntil (program s.pc) (fun st => st.pc = continuation s) s u)
    (returned : u.pc = continuation s) (decision : MaterializingDecision s enr i) :
    ∃ (v w : State) (n : Nat), n≤1504 ∧
      RetiresUntil (program s.pc) (fun st => st.pc = continuation s) n v w := by
  obtain ⟨v,w,head,observed,rest,first,setup,ready,child,following,completed,bound⟩ :=
    native_record_call_trace entry children run returned decision
  have away : ∀ event ∈ observed, childEventPC .copy event ≠ continuation s := by
    intro event member
    have all := completed.1.events_away entry children
    have hit := all (.child .copy event) (by simp [member])
    exact hit
  exact ⟨v,w,observed.length,bound,child_retires children ready child away⟩

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- The bounded child segment lies on the actual first-return execution: the
parent reaches it, retires its complete child trace, then reaches the return. -/
theorem native_record_child_segment {s u : State} {i : Nat}
    (entry : Entry s enr) (children : CheckedChildren)
    (run : StepsUntil (program s.pc) (fun st => st.pc = continuation s) s u)
    (returned : u.pc = continuation s) (decision : MaterializingDecision s enr i) :
    ∃ (v w : State) (n : Nat), n≤1504 ∧
      StepsUntil (program s.pc) (fun st => st.pc = continuation s) s v ∧
      RetiresUntil (program s.pc) (fun st => st.pc = continuation s) n v w ∧
      StepsUntil (program s.pc) (fun st => st.pc = continuation s) w u := by
  obtain ⟨v,w,head,observed,rest,first,setup,ready,child,following,completed,bound⟩ :=
    native_record_call_trace entry children run returned decision
  have all := completed.1.events_away entry children
  have beforeAway : ∀ event ∈ head, eventPC event ≠ continuation s := by
    intro event member
    exact all event (by simp [member])
  have childAway : ∀ event ∈ observed, childEventPC .copy event ≠ continuation s := by
    intro event member
    exact all (.child .copy event) (by simp [member])
  have afterAway : ∀ event ∈ rest, eventPC event ≠ continuation s := by
    intro event member
    exact all event (by simp [member])
  exact ⟨v,w,observed.length,bound,first.nativeUntil children beforeAway,
    child_retires children ready child childAway,following.nativeUntil children afterAway⟩

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- The fixed endpoint setup reaches site 12's actual child entry in every
completed replay, and the linked child trace is bounded by 23 retirements. -/
theorem endpoint_suffix_is_linked {s t : State} {tail : List Event}
    (entry : Entry s enr) (children : CheckedChildren)
    (suffix : Replay s.pc (continuation s) (endpointLinked s) tail t)
    (returned : t.pc=continuation s) :
    ∃ (w : State) (observed : List (Observation .endpoint)) (rest : List Event),
      tail=observed.map (Event.child .endpoint)++rest ∧
      ChildEntry (endpointLinked s) .endpoint ∧ ChildCompleted (endpointLinked s) w .endpoint observed ∧
      Replay s.pc (continuation s) w rest t ∧ observed.length ≤ 23 := by
  have childPCeq : (endpointLinked s).pc=childPC s.pc .endpoint := rfl
  have childLink : (endpointLinked s).readReg64 .lr=sitePC s.pc 13 :=
    site_edge _ 12 13 4#64 (by decide)
  cases suffix with
  | done => exact (child_not_return entry .endpoint (childPCeq.symm.trans returned)).elim
  | next site live inside pc fetch rest =>
    exact (child_not_caller entry .endpoint site (childPCeq.symm.trans pc)).elim
  | @child v w t rest kind observed site bound pc link ready native following =>
    have expected : sitePC s.pc 12+4#64=sitePC s.pc 13 :=
      site_edge s.pc 12 13 4#64 (by decide)
    have eqpc : sitePC s.pc site=sitePC s.pc 12 := by
      have h := congrArg (fun x : Address => x-4#64) (link.symm.trans (childLink.trans expected.symm))
      simpa using h
    have eqsite : site=12 := sitePC_injective entry eqpc
    subst site
    have eqkind : kind = .endpoint := Option.some.inj (bound.symm.trans (by rfl))
    subst kind
    have length := child_retirement_bound children ready native
    exact ⟨w,observed,rest,rfl,ready,native,following,length⟩

/-- The mandatory endpoint child executes as a contiguous bounded segment on
every actual native first-return path. -/
theorem native_endpoint_child_segment {s u : State}
    (entry : Entry s enr) (children : CheckedChildren)
    (run : StepsUntil (program s.pc) (fun st => st.pc = continuation s) s u)
    (returned : u.pc = continuation s) :
    ∃ (v w : State) (n : Nat), n≤23 ∧
      StepsUntil (program s.pc) (fun st => st.pc = continuation s) s v ∧
      RetiresUntil (program s.pc) (fun st => st.pc = continuation s) n v w ∧
      StepsUntil (program s.pc) (fun st => st.pc = continuation s) w u := by
  have initial := (prologue entry).append (endpoint_setup entry)
  obtain ⟨t,tail,suffix,completed⟩ := (complete_and_progress entry children).2 _ _ initial
  obtain ⟨events,executed⟩ := native_first_return_spec entry children run returned
  have same := Replay.unique entry children completed.1 completed.2.1 executed.completed.1 returned
  have tu : t=u := same.1
  subst t
  obtain ⟨w,observed,rest,split,ready,child,following,bound⟩ :=
    endpoint_suffix_is_linked entry children suffix returned
  have all := completed.1.events_away entry children
  have beforeAway : ∀ event ∈ (setupEvents s ++ [7,8,9,10,11,12].map (marked s)),
      eventPC event ≠ continuation s := by
    intro event member
    exact all event (List.mem_append_left tail member)
  have childAway : ∀ event ∈ observed, childEventPC .endpoint event ≠ continuation s := by
    intro event member
    apply all (.child .endpoint event)
    simp [split,member]
  have afterAway : ∀ event ∈ rest, eventPC event ≠ continuation s := by
    intro event member
    apply all event
    simp [split,member]
  exact ⟨endpointLinked s,w,observed.length,bound,initial.nativeUntil children beforeAway,
    child_retires children ready child childAway,following.nativeUntil children afterAway⟩

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem equal_suffix_is_linked {s v t : State} {tail : List Event}
    (entry : Entry s enr) (children : CheckedChildren)
    (suffix : Replay s.pc (continuation s) (equalLinked s v) tail t)
    (returned : t.pc=continuation s) :
    ∃ (w : State) (observed : List (Observation .equal)) (rest : List Event),
      tail=observed.map (Event.child .equal)++rest ∧
      ChildEntry (equalLinked s v) .equal ∧ ChildCompleted (equalLinked s v) w .equal observed ∧
      Replay s.pc (continuation s) w rest t ∧ observed.length ≤ 229 := by
  have childPCeq : (equalLinked s v).pc=childPC s.pc .equal := rfl
  have childLink : (equalLinked s v).readReg64 .lr=sitePC s.pc 19 :=
    site_edge _ 18 19 4#64 (by decide)
  cases suffix with
  | done => exact (child_not_return entry .equal (childPCeq.symm.trans returned)).elim
  | next site live inside pc fetch rest =>
    exact (child_not_caller entry .equal site (childPCeq.symm.trans pc)).elim
  | @child _ w t rest kind observed site bound pc link ready native following =>
    have expected : sitePC s.pc 18+4#64=sitePC s.pc 19 :=
      site_edge s.pc 18 19 4#64 (by decide)
    have eqpc : sitePC s.pc site=sitePC s.pc 18 := by
      have h := congrArg (fun x : Address => x-4#64) (link.symm.trans (childLink.trans expected.symm))
      simpa using h
    have eqsite : site=18 := sitePC_injective entry eqpc
    subst site
    have eqkind : kind = .equal := Option.some.inj (bound.symm.trans (by rfl))
    subst kind
    have length := child_retirement_bound children ready native
    rw [prepared_equal_cap] at length
    exact ⟨w,observed,rest,rfl,ready,native,following,length⟩

theorem native_equal_child_segment {s u : State}
    (entry : Entry s enr) (children : CheckedChildren)
    (run : StepsUntil (program s.pc) (fun st => st.pc = continuation s) s u)
    (returned : u.pc = continuation s)
    (available : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 ≠ 0#64) :
    ∃ (v w : State) (n : Nat), n≤229 ∧
      StepsUntil (program s.pc) (fun st => st.pc = continuation s) s v ∧
      RetiresUntil (program s.pc) (fun st => st.pc = continuation s) n v w ∧
      StepsUntil (program s.pc) (fun st => st.pc = continuation s) w u := by
  obtain ⟨v,trace,convert,ep⟩ := convert_endpoint entry children
  obtain ⟨ip4,ip6,udp4,udp6,layout⟩ := entry.endpointFields
  have projected := udp_projection_eq layout
  have value : v.readReg64 .x0 = (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 := by
    exact (congrArg Prod.fst (Except.ok.inj (ep.typed.symm.trans projected)))
  have nonzero : v.readReg64 .x0 ≠ 0#64 := value.symm ▸ available
  have initial := (prologue entry).append (convert.append (equal_setup entry ep nonzero))
  obtain ⟨t,tail,suffix,completed⟩ := (complete_and_progress entry children).2 _ _ initial
  obtain ⟨events,executed⟩ := native_first_return_spec entry children run returned
  have same := Replay.unique entry children completed.1 completed.2.1 executed.completed.1 returned
  have tu : t=u := same.1
  subst t
  obtain ⟨w,observed,rest,split,ready,child,following,bound⟩ :=
    equal_suffix_is_linked entry children suffix returned
  have all := completed.1.events_away entry children
  have beforeAway : ∀ event ∈ (setupEvents s ++
      (([7,8,9,10,11,12].map (marked s)) ++ trace.map (Event.child .endpoint)) ++ equalEvents s),
      eventPC event ≠ continuation s := by
    intro event member
    exact all event (List.mem_append_left tail member)
  have childAway : ∀ event ∈ observed, childEventPC .equal event ≠ continuation s := by
    intro event member
    apply all (.child .equal event)
    simp [split,member]
  have afterAway : ∀ event ∈ rest, eventPC event ≠ continuation s := by
    intro event member
    apply all event
    simp [split,member]
  exact ⟨equalLinked s v,w,observed.length,bound,initial.nativeUntil children beforeAway,
    child_retires children ready child childAway,following.nativeUntil children afterAway⟩

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem find_suffix_is_linked {s v t : State} {tail : List Event}
    (entry : Entry s enr) (children : CheckedChildren)
    (suffix : Replay s.pc (continuation s) (findLinked s v) tail t)
    (returned : t.pc=continuation s) :
    ∃ (w : State) (observed : List (Observation .find)) (rest : List Event),
      tail=observed.map (Event.child .find)++rest ∧
      ChildEntry (findLinked s v) .find ∧ ChildCompleted (findLinked s v) w .find observed ∧
      Replay s.pc (continuation s) w rest t ∧ observed.length ≤ 105658 := by
  have childPCeq : (findLinked s v).pc=childPC s.pc .find := rfl
  have childLink : (findLinked s v).readReg64 .lr=sitePC s.pc 25 :=
    site_edge _ 24 25 4#64 (by decide)
  cases suffix with
  | done => exact (child_not_return entry .find (childPCeq.symm.trans returned)).elim
  | next site live inside pc fetch rest =>
    exact (child_not_caller entry .find site (childPCeq.symm.trans pc)).elim
  | @child _ w t rest kind observed site bound pc link ready native following =>
    have expected : sitePC s.pc 24+4#64=sitePC s.pc 25 :=
      site_edge s.pc 24 25 4#64 (by decide)
    have eqpc : sitePC s.pc site=sitePC s.pc 24 := by
      have h := congrArg (fun x : Address => x-4#64) (link.symm.trans (childLink.trans expected.symm))
      simpa using h
    have eqsite : site=24 := sitePC_injective entry eqpc
    subst site
    have eqkind : kind = .find := Option.some.inj (bound.symm.trans (by rfl))
    subst kind
    have length := child_retirement_bound children ready native
    exact ⟨w,observed,rest,rfl,ready,native,following,length⟩

theorem native_find_child_segment {s u : State}
    (entry : Entry s enr) (children : CheckedChildren)
    (run : StepsUntil (program s.pc) (fun st => st.pc = continuation s) s u)
    (returned : u.pc = continuation s)
    (available : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 ≠ 0#64)
    (foreign : (view s).localId ≠ (decodedRecord s enr).id) :
    ∃ (v w : State) (n : Nat), n≤105658 ∧
      StepsUntil (program s.pc) (fun st => st.pc = continuation s) s v ∧
      RetiresUntil (program s.pc) (fun st => st.pc = continuation s) n v w ∧
      StepsUntil (program s.pc) (fun st => st.pc = continuation s) w u := by
  obtain ⟨v,epTrace,convert,ep⟩ := convert_endpoint entry children
  obtain ⟨ip4,ip6,udp4,udp6,layout⟩ := entry.endpointFields
  have projected := udp_projection_eq layout
  have value : v.readReg64 .x0 = (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 :=
    congrArg Prod.fst (Except.ok.inj (ep.typed.symm.trans projected))
  have nonzero : v.readReg64 .x0 ≠ 0#64 := value.symm ▸ available
  obtain ⟨q,eqTrace,comparison,self⟩ := compare_local entry children ep nonzero
  have foreign' : (view s).localId ≠ Discv5.LogDistance.ARM64.readNodeId s.mem (enrBase s) := foreign
  let before := setupEvents s ++ (([7,8,9,10,11,12].map (marked s)) ++ epTrace.map (Event.child .endpoint)) ++
    (equalEvents s ++ eqTrace.map (Event.child .equal)) ++ ([19,20,21,22,23,24].map (marked s))
  have initial : Replay s.pc (continuation s) s before (findLinked s q) := by
    simpa [before,List.append_assoc] using (prologue entry).append (convert.append (comparison.append (find_setup entry self foreign')))
  obtain ⟨t,tail,suffix,completed⟩ := (complete_and_progress entry children).2 _ _ initial
  obtain ⟨events,executed⟩ := native_first_return_spec entry children run returned
  have same := Replay.unique entry children completed.1 completed.2.1 executed.completed.1 returned
  have tu : t=u := same.1
  subst t
  obtain ⟨w,observed,rest,split,ready,child,following,bound⟩ :=
    find_suffix_is_linked entry children suffix returned
  have all := completed.1.events_away entry children
  have beforeAway : ∀ event ∈ before, eventPC event ≠ continuation s := by
    intro event member
    exact all event (List.mem_append_left tail member)
  have childAway : ∀ event ∈ observed, childEventPC .find event ≠ continuation s := by
    intro event member
    apply all (.child .find event)
    simp [split,member]
  have afterAway : ∀ event ∈ rest, eventPC event ≠ continuation s := by
    intro event member
    apply all event
    simp [split,member]
  exact ⟨findLinked s q,w,observed.length,bound,initial.nativeUntil children beforeAway,
    child_retires children ready child childAway,following.nativeUntil children afterAway⟩

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- A real wrapper prefix ending at a checked linked entry places the complete
child on every actual first-return path, with the child's retirement cap. -/
theorem native_linked_child_segment {s u v : State} {head : List Event} {site : Site} {kind : Child} {limit : Nat}
    (entry : Entry s enr) (children : CheckedChildren)
    (run : StepsUntil (program s.pc) (fun st => st.pc = continuation s) s u)
    (returned : u.pc = continuation s)
    (initial : Replay s.pc (continuation s) s head v)
    (pc : v.pc=childPC s.pc kind) (link : v.readReg64 .lr=sitePC s.pc site+4#64)
    (binding : childAt site=some kind) (cap : childRetirementBound v kind≤limit) :
    ∃ (w : State) (n : Nat), n≤limit ∧
      StepsUntil (program s.pc) (fun st => st.pc = continuation s) s v ∧
      RetiresUntil (program s.pc) (fun st => st.pc = continuation s) n v w ∧
      StepsUntil (program s.pc) (fun st => st.pc = continuation s) w u := by
  obtain ⟨t,tail,suffix,completed⟩ := (complete_and_progress entry children).2 _ _ initial
  obtain ⟨events,executed⟩ := native_first_return_spec entry children run returned
  have same := Replay.unique entry children completed.1 completed.2.1 executed.completed.1 returned
  have tu : t=u := same.1
  subst t
  cases suffix with
  | done => exact (child_not_return entry kind (pc.symm.trans returned)).elim
  | next other live inside here fetch rest =>
    exact (child_not_caller entry kind other (pc.symm.trans here)).elim
  | @child _ w u rest actual observed other bound here linked ready native following =>
    have eqpc : sitePC s.pc other=sitePC s.pc site := by
      have h := congrArg (fun x : Address => x-4#64) (linked.symm.trans link)
      simpa using h
    have eqsite : other=site := sitePC_injective entry eqpc
    subst other
    have eqkind : actual=kind := Option.some.inj (bound.symm.trans binding)
    subst actual
    have traceBound := child_retirement_bound children ready native
    have all := completed.1.events_away entry children
    have beforeAway : ∀ event ∈ head, eventPC event ≠ continuation s := by
      intro event member
      exact all event (List.mem_append_left _ member)
    have childAway : ∀ event ∈ observed, childEventPC kind event ≠ continuation s := by
      intro event member
      apply all (.child kind event)
      simp [member]
    have afterAway : ∀ event ∈ rest, eventPC event ≠ continuation s := by
      intro event member
      apply all event
      simp [member]
    exact ⟨w,observed.length,Nat.le_trans traceBound cap,initial.nativeUntil children beforeAway,
      child_retires children ready native childAway,following.nativeUntil children afterAway⟩

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem native_bucket_child_segment {s u : State}
    (entry : Entry s enr) (children : CheckedChildren)
    (run : StepsUntil (program s.pc) (fun st => st.pc = continuation s) s u)
    (returned : u.pc = continuation s)
    (available : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 ≠ 0#64)
    (foreign : (view s).localId ≠ (decodedRecord s enr).id) (new : findIndex s enr = none) :
    ∃ (v w : State) (n : Nat), n≤58 ∧
      StepsUntil (program s.pc) (fun st => st.pc = continuation s) s v ∧
      RetiresUntil (program s.pc) (fun st => st.pc = continuation s) n v w ∧
      StepsUntil (program s.pc) (fun st => st.pc = continuation s) w u := by
  obtain ⟨a,epTrace,convert,ep⟩ := convert_endpoint entry children
  obtain ⟨ip4,ip6,udp4,udp6,layout⟩ := entry.endpointFields
  have projected := udp_projection_eq layout
  have value : a.readReg64 .x0 = (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 :=
    congrArg Prod.fst (Except.ok.inj (ep.typed.symm.trans projected))
  have nonzero : a.readReg64 .x0 ≠ 0#64 := value.symm ▸ available
  obtain ⟨b,eqTrace,comparison,self⟩ := compare_local entry children ep nonzero
  have foreign' : (view s).localId ≠ Discv5.LogDistance.ARM64.readNodeId s.mem (enrBase s) := foreign
  obtain ⟨c,routeTrace,routing,phase⟩ := route entry children self foreign'
  have initial := (prologue entry).append (convert.append (comparison.append (routing.append (bucket_setup entry phase new))))
  obtain ⟨w,n,bound,first,child,last⟩ := native_linked_child_segment (site:=42) (kind:=.bucket) (limit:=58)
    entry children run returned initial rfl rfl rfl (Nat.le_refl _)
  exact ⟨bucketLinked s c,w,n,bound,first,child,last⟩

theorem native_known_fits_child_segment {s u : State} {i : Nat}
    (entry : Entry s enr) (children : CheckedChildren)
    (run : StepsUntil (program s.pc) (fun st => st.pc = continuation s) s u)
    (returned : u.pc = continuation s)
    (available : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 ≠ 0#64)
    (foreign : (view s).localId ≠ (decodedRecord s enr).id) (known : findIndex s enr = some i)
    (fresh : ((view s).slots i).sequence.toNat < enr.seq.toNat) :
    ∃ (v w : State) (n : Nat), n≤90264 ∧
      StepsUntil (program s.pc) (fun st => st.pc = continuation s) s v ∧
      RetiresUntil (program s.pc) (fun st => st.pc = continuation s) n v w ∧
      StepsUntil (program s.pc) (fun st => st.pc = continuation s) w u := by
  obtain ⟨a,epTrace,convert,ep⟩ := convert_endpoint entry children
  obtain ⟨ip4,ip6,udp4,udp6,layout⟩ := entry.endpointFields
  have projected := udp_projection_eq layout
  have value : a.readReg64 .x0 = (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 :=
    congrArg Prod.fst (Except.ok.inj (ep.typed.symm.trans projected))
  have nonzero : a.readReg64 .x0 ≠ 0#64 := value.symm ▸ available
  obtain ⟨b,eqTrace,comparison,self⟩ := compare_local entry children ep nonzero
  have foreign' : (view s).localId ≠ Discv5.LogDistance.ARM64.readNodeId s.mem (enrBase s) := foreign
  obtain ⟨c,routeTrace,routing,phase⟩ := route entry children self foreign'
  obtain ⟨prepared,setup⟩ := known_fits_setup entry phase known fresh
  have initial := (prologue entry).append (convert.append (comparison.append (routing.append prepared)))
  obtain ⟨w,n,bound,first,child,last⟩ := native_linked_child_segment (site:=35) (kind:=.fits) (limit:=90264)
    entry children run returned initial rfl rfl rfl (Nat.le_refl _)
  exact ⟨knownFitsLinked s c enr i,w,n,bound,first,child,last⟩

theorem native_new_fits_child_segment {s u : State}
    (entry : Entry s enr) (children : CheckedChildren)
    (run : StepsUntil (program s.pc) (fun st => st.pc = continuation s) s u)
    (returned : u.pc = continuation s)
    (available : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 ≠ 0#64)
    (foreign : (view s).localId ≠ (decodedRecord s enr).id) (new : findIndex s enr = none) :
    ∃ (v w : State) (n : Nat), n≤90264 ∧
      StepsUntil (program s.pc) (fun st => st.pc = continuation s) s v ∧
      RetiresUntil (program s.pc) (fun st => st.pc = continuation s) n v w ∧
      StepsUntil (program s.pc) (fun st => st.pc = continuation s) w u := by
  obtain ⟨a,epTrace,convert,ep⟩ := convert_endpoint entry children
  obtain ⟨ip4,ip6,udp4,udp6,layout⟩ := entry.endpointFields
  have projected := udp_projection_eq layout
  have value : a.readReg64 .x0 = (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 :=
    congrArg Prod.fst (Except.ok.inj (ep.typed.symm.trans projected))
  have nonzero : a.readReg64 .x0 ≠ 0#64 := value.symm ▸ available
  obtain ⟨b,eqTrace,comparison,self⟩ := compare_local entry children ep nonzero
  have foreign' : (view s).localId ≠ Discv5.LogDistance.ARM64.readNodeId s.mem (enrBase s) := foreign
  obtain ⟨c,routeTrace,routing,phase⟩ := route entry children self foreign'
  obtain ⟨t,events,prepared,setup,saved,remote,record,hdr⟩ := new_fits_setup entry children phase new
  have initial := (prologue entry).append (convert.append (comparison.append (routing.append prepared)))
  obtain ⟨w,n,bound,first,child,last⟩ := native_linked_child_segment (site:=48) (kind:=.fits) (limit:=90264)
    entry children run returned initial rfl rfl rfl (Nat.le_refl _)
  exact ⟨newFitsLinked s t enr,w,n,bound,first,child,last⟩

theorem native_member_count_child_segment {s u : State}
    (entry : Entry s enr) (children : CheckedChildren)
    (run : StepsUntil (program s.pc) (fun st => st.pc = continuation s) s u)
    (returned : u.pc = continuation s)
    (available : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 ≠ 0#64)
    (foreign : (view s).localId ≠ (decodedRecord s enr).id) (new : findIndex s enr = none)
    (allowed : fits (view s) (expectedEndpoint s) (selectedBucket s enr) 0 = true) :
    ∃ (v w : State) (n : Nat), n≤7523 ∧
      StepsUntil (program s.pc) (fun st => st.pc = continuation s) s v ∧
      RetiresUntil (program s.pc) (fun st => st.pc = continuation s) n v w ∧
      StepsUntil (program s.pc) (fun st => st.pc = continuation s) w u := by
  obtain ⟨a,epTrace,convert,ep⟩ := convert_endpoint entry children
  obtain ⟨ip4,ip6,udp4,udp6,layout⟩ := entry.endpointFields
  have projected := udp_projection_eq layout
  have value : a.readReg64 .x0 = (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 :=
    congrArg Prod.fst (Except.ok.inj (ep.typed.symm.trans projected))
  have nonzero : a.readReg64 .x0 ≠ 0#64 := value.symm ▸ available
  obtain ⟨b,eqTrace,comparison,self⟩ := compare_local entry children ep nonzero
  have foreign' : (view s).localId ≠ Discv5.LogDistance.ARM64.readNodeId s.mem (enrBase s) := foreign
  obtain ⟨c,routeTrace,routing,phase⟩ := route entry children self foreign'
  obtain ⟨t,events,fitTrace,fitPhase⟩ := new_fit_route entry children phase new
  have cursor := fitPhase.cursor
  rw [if_pos allowed] at cursor
  have target := (call_destination s.pc (i:=53) (callee:=.count) (delta:=-948#64) (by decide)).2.2
  obtain ⟨prepared,setup⟩ := count_setup (start:=50) (a:=51) (b:=52) (call:=53) (next:=54)
    entry cursor fitPhase.frame fitPhase.sp fitPhase.header fitPhase.bucket 1 (-948#64)
    rfl rfl rfl rfl (by decide) target
  have initial := (prologue entry).append (convert.append (comparison.append (routing.append (fitTrace.append prepared))))
  obtain ⟨w,n,bound,first,child,last⟩ := native_linked_child_segment (site:=53) (kind:=.count) (limit:=7523)
    entry children run returned initial rfl rfl rfl (Nat.le_refl _)
  exact ⟨countLinked s t enr 50 1,w,n,bound,first,child,last⟩

theorem native_replacement_count_child_segment {s u : State}
    (entry : Entry s enr) (children : CheckedChildren)
    (run : StepsUntil (program s.pc) (fun st => st.pc = continuation s) s u)
    (returned : u.pc = continuation s)
    (available : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 ≠ 0#64)
    (foreign : (view s).localId ≠ (decodedRecord s enr).id) (new : findIndex s enr = none)
    (allowed : fits (view s) (expectedEndpoint s) (selectedBucket s enr) 0 = true)
    (saturated : 16≤(countView s (selectedBucket s enr) 1).count) :
    ∃ (v w : State) (n : Nat), n≤7523 ∧
      StepsUntil (program s.pc) (fun st => st.pc = continuation s) s v ∧
      RetiresUntil (program s.pc) (fun st => st.pc = continuation s) n v w ∧
      StepsUntil (program s.pc) (fun st => st.pc = continuation s) w u := by
  obtain ⟨a,epTrace,convert,ep⟩ := convert_endpoint entry children
  obtain ⟨ip4,ip6,udp4,udp6,layout⟩ := entry.endpointFields
  have projected := udp_projection_eq layout
  have value : a.readReg64 .x0 = (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 :=
    congrArg Prod.fst (Except.ok.inj (ep.typed.symm.trans projected))
  have nonzero : a.readReg64 .x0 ≠ 0#64 := value.symm ▸ available
  obtain ⟨b,eqTrace,comparison,self⟩ := compare_local entry children ep nonzero
  have foreign' : (view s).localId ≠ Discv5.LogDistance.ARM64.readNodeId s.mem (enrBase s) := foreign
  obtain ⟨c,routeTrace,routing,phase⟩ := route entry children self foreign'
  obtain ⟨t,events,fitTrace,fitPhase⟩ := new_fit_route entry children phase new
  obtain ⟨v,memberEvents,memberTrace,memberPhase⟩ := count_members entry children fitPhase allowed
  obtain ⟨tested,at56⟩ := count_members_test entry memberPhase
  have carry : ConditionHolds .CS (afterMembersCmp s v).pstate = true := by
    change (Discv5.Model.Closer.ARM64.compareFlags (v.readReg64 .x0) 16#64).c = true
    rw [Discv5.Model.Closer.ARM64.compare_carry,memberPhase.count,expected_count_nat]
    exact decide_eq_true saturated
  obtain ⟨guard,at59⟩ := at56.conditional (j:=59) entry .CS 12#64 true rfl carry (by decide)
  let a := (afterMembersCmp s v).setPC (sitePC s.pc 59)
  have cursor : Cursor s 59 a := at59
  have target := (call_destination s.pc (i:=62) (callee:=.count) (delta:=-984#64) (by decide)).2.2
  obtain ⟨prepared,setup⟩ := count_setup (start:=59) (a:=60) (b:=61) (call:=62) (next:=63)
    entry cursor (show StackFrame s a.mem from memberPhase.frame) (show a.sp=privateSP s from memberPhase.sp)
    (show a.readReg64 (.gpr 28)=scratchBase s from memberPhase.header)
    (show a.readReg64 (.gpr 22)=selectedBucket s enr from memberPhase.bucketReg)
    2 (-984#64) rfl rfl rfl rfl (by decide) target
  have initial := (prologue entry).append (convert.append (comparison.append (routing.append
    (fitTrace.append (memberTrace.append (tested.append (guard.append prepared)))))))
  obtain ⟨w,n,bound,first,child,last⟩ := native_linked_child_segment (site:=62) (kind:=.count) (limit:=7523)
    entry children run returned initial rfl rfl rfl (Nat.le_refl _)
  exact ⟨countLinked s a enr 59 2,w,n,bound,first,child,last⟩

/-- A wrapper call in a completed replay executes the linked child and resumes
at that child's actual return, without inventing an intermediate execution. -/
theorem completed_call_step {s v t : State} {events : List Event} {site : Site} {kind : Child}
    (entry : Entry s enr) (run : Replay s.pc (continuation s) v events t)
    (returned : t.pc = continuation s) (here : v.pc = sitePC s.pc site)
    (binding : childAt site = some kind) :
    ∃ (w : State) (observed : List (Observation kind)) (tail : List Event),
      events = .caller (observe v instructions[site.val]!) :: (observed.map (Event.child kind) ++ tail) ∧
      Replay s.pc (continuation s) v
        (.caller (observe v instructions[site.val]!) :: observed.map (Event.child kind)) w ∧
      ChildEntry ((program s.pc).evalInst instructions[site.val]! v) kind ∧
      ChildCompleted ((program s.pc).evalInst instructions[site.val]! v) w kind observed ∧
      Replay s.pc (continuation s) w tail t := by
  have linked := native_call_enters_linked_child here binding
  cases run with
  | done =>
    have addr := here.symm.trans returned
    exfalso
    apply entry.returnOutside (callerCode s) (by simp [codeRegions])
    rw [← addr]
    exact caller_inside entry site
  | @next current final es other live inside pc fetch rest =>
    have eqsite := sitePC_injective entry (pc.symm.trans here)
    subst other
    cases rest with
    | done => exact (child_not_return entry kind (linked.1.symm.trans returned)).elim
    | next other live inside pc fetch rest =>
      exact (child_not_caller entry kind other (linked.1.symm.trans pc)).elim
    | @child _ middle _ es actual observed other bound childPc link ready native tail =>
      have eqpc : sitePC s.pc other = sitePC s.pc site := by
        have h := congrArg (fun x : Address => x-4#64) (link.symm.trans linked.2)
        simpa using h
      have eqsite := sitePC_injective entry eqpc
      subst other
      have eqkind := Option.some.inj (bound.symm.trans binding)
      subst actual
      exact ⟨middle,observed,es,rfl,
        (by simpa only [List.append_nil] using
          (Replay.next site live inside pc fetch (.child site bound childPc link ready native (.done _)))),
        ready,native,tail⟩
  | child other bound pc link ready native tail =>
    exact (child_not_caller entry _ site (pc.symm.trans here)).elim

/-- A non-call wrapper instruction advances along an actual checked CFG edge. -/
theorem completed_noncall_step {s v t : State} {events : List Event} {site : Site}
    (entry : Entry s enr) (run : Replay s.pc (continuation s) v events t)
    (returned : t.pc = continuation s) (live : t.status = .Running)
    (here : v.pc = sitePC s.pc site) (noncall : childAt site = none)
    (nonreturn : site.val ≠ 110) :
    ∃ (next : Site) (tail : List Event),
      next.val ∈ wrapperEdges site.val ∧
      ((program s.pc).evalInst instructions[site.val]! v).pc = sitePC s.pc next ∧
      Replay s.pc (continuation s) v [.caller (observe v instructions[site.val]!)]
        ((program s.pc).evalInst instructions[site.val]! v) ∧
      events = .caller (observe v instructions[site.val]!) :: tail ∧
      Replay s.pc (continuation s) ((program s.pc).evalInst instructions[site.val]! v) tail t := by
  cases run with
  | done =>
    have addr := here.symm.trans returned
    exfalso
    apply entry.returnOutside (callerCode s) (by simp [codeRegions])
    rw [← addr]
    exact caller_inside entry site
  | @next current final es other running inside pc fetch rest =>
    have eqsite := sitePC_injective entry (pc.symm.trans here)
    subst other
    obtain ⟨next,edge,target⟩ := native_noncall_successor here noncall nonreturn (rest.starts_running live)
    exact ⟨next,es,edge,target,.next site running inside pc fetch (.done _),rfl,rest⟩
  | child other bound pc link ready native tail =>
    exact (child_not_caller entry _ site (pc.symm.trans here)).elim

/-- Charge an actual replay along strictly increasing wrapper edges, once the
reachable call arguments and final return have been established. -/
theorem completed_replay_charge_of_reachable_bounds {s t : State}
    (entry : Entry s enr) (children : CheckedChildren)
    (returned : t.pc = continuation s) (live : t.status = .Running)
    (caps : ∀ {v : State} {head : List Event} (_pref : Replay s.pc (continuation s) s head v)
      (site : Site) (kind : Child), v.pc = sitePC s.pc site → childAt site = some kind →
      1 + childRetirementBound ((program s.pc).evalInst instructions[site.val]! v) kind ≤ wrapperSiteCharge site.val)
    (last : ∀ {v : State} {head events : List Event}, Replay s.pc (continuation s) s head v →
      v.pc = sitePC s.pc 110 → Replay s.pc (continuation s) v events t → events.length ≤ 1) :
    ∀ (site : Site) {v : State} {head events : List Event},
      Replay s.pc (continuation s) s head v → v.pc = sitePC s.pc site →
      Replay s.pc (continuation s) v events t → events.length ≤ wrapperRemainingCharge site.val := by
  intro site
  have go : ∀ n : Nat, ∀ (site : Site) {v : State} {head events : List Event},
      111-site.val ≤ n → Replay s.pc (continuation s) s head v → v.pc = sitePC s.pc site →
      Replay s.pc (continuation s) v events t → events.length ≤ wrapperRemainingCharge site.val := by
    intro n
    induction n with
    | zero =>
      intro site v head events measure
      have := site.isLt
      omega
    | succ n ih =>
      intro site v head events measure pref here run
      by_cases final : site.val = 110
      · have eqsite : site = 110 := Fin.ext final
        subst site
        have bound := last pref here run
        change events.length ≤ wrapperRemainingCharge 110
        have charge := of_decide_eq_true (List.all_eq_true.mp wrapper_charge_at_site 110 (by decide))
        have one : 1 ≤ wrapperSiteCharge 110 := by decide
        omega
      · cases bound : childAt site with
        | none =>
          obtain ⟨next,tail,edge,target,step,eventsEq,rest⟩ :=
            completed_noncall_step entry run returned live here bound final
          have forward := wrapper_edge_increases site.val next.val site.isLt edge
          have remaining := ih next (by omega) (pref.append step) target rest
          have chargeAll := List.all_eq_true.mp wrapper_charge_edges site.val (List.mem_range.mpr site.isLt)
          have charge := of_decide_eq_true (List.all_eq_true.mp chargeAll next.val edge)
          have one : 1 ≤ wrapperSiteCharge site.val := by
            simp only [wrapperSiteCharge]
            omega
          simp only [eventsEq,List.length_cons]
          omega
        | some kind =>
          obtain ⟨w,observed,tail,eventsEq,step,ready,native,rest⟩ :=
            completed_call_step entry run returned here bound
          have linked := native_call_enters_linked_child here bound
          obtain ⟨next,_,edge,target⟩ := callsite_return_successor bound linked.2 native
          have forward := wrapper_edge_increases site.val next.val site.isLt edge
          have remaining := ih next (by omega) (pref.append step) target rest
          have chargeAll := List.all_eq_true.mp wrapper_charge_edges site.val (List.mem_range.mpr site.isLt)
          have charge := of_decide_eq_true (List.all_eq_true.mp chargeAll next.val edge)
          have cap := caps pref site kind here bound
          have observedBound := child_retirement_bound children ready native
          simp only [eventsEq,List.length_cons,List.length_append,List.length_map]
          omega
  intro v head events pref here run
  exact go (111-site.val) site (Nat.le_refl _) pref here run

/-- A finite native prefix fits the all-sites cap once the two reachable-state
obligations of the accounting induction have been discharged. -/
theorem native_prefix_uniform_of_reachable_bounds {s t : State} {events : List Event}
    (entry : Entry s enr) (children : CheckedChildren) (complete : Completed s t events)
    (caps : ∀ {v : State} {head : List Event}, Replay s.pc (continuation s) s head v →
      ∀ (site : Site) (kind : Child), v.pc = sitePC s.pc site → childAt site = some kind →
      1 + childRetirementBound ((program s.pc).evalInst instructions[site.val]! v) kind ≤ wrapperSiteCharge site.val)
    (last : ∀ {v : State} {head tail : List Event}, Replay s.pc (continuation s) s head v →
      v.pc = sitePC s.pc 110 → Replay s.pc (continuation s) v tail t → tail.length ≤ 1)
    {n : Nat} {u : State}
    (segment : RetiresUntil (program s.pc) (fun st => st.pc = continuation s) n s u) :
    n ≤ 305450 := by
  have init : s.pc = sitePC s.pc 0 := by simp [sitePC]
  have count := completed_replay_charge_of_reachable_bounds entry children complete.2.1 complete.2.2
    caps last 0 (.done s) init complete.1
  change events.length ≤ wrapperRemainingCharge 0 at count
  rw [wrapper_total_charge] at count
  have bounded := native_prefix_budget_from_trace entry children complete n u segment
  omega

/-- Once the restored link register equals the continuation, the actual final
RET instruction is the only remaining wrapper event. -/
theorem completed_final_ret {s v t : State} {events : List Event}
    (entry : Entry s enr) (run : Replay s.pc (continuation s) v events t)
    (here : v.pc = sitePC s.pc 110) (link : v.readReg64 .lr = continuation s)
    (returned : t.pc = continuation s) : events.length ≤ 1 := by
  cases run with
  | done => simp
  | @next current final tail site live inside pc fetch rest =>
    have eqsite := sitePC_injective entry (pc.symm.trans here)
    subst site
    have ret : ((program s.pc).evalInst instructions[110]! v).pc = continuation s := by
      change v.readReg64 .lr = continuation s
      exact link
    cases rest with
    | done => simp
    | next other live inside pc fetch rest => exact (inside ret).elim
    | child other bound pc link ready native rest =>
      exact (child_not_return entry _ (pc.symm.trans ret)).elim
  | child site bound pc link ready native rest =>
    exact (child_not_caller entry _ 110 (pc.symm.trans here)).elim

/-- At a linked call reached from its immediate predecessor, all fixed-size
arguments are established by the real predecessor instruction. The only
remaining argument-dependent case is the record copy at site 102. -/
theorem call_charge_from_predecessor {s v old : State} {site before : Site} {kind : Child}
    (binding : childAt site = some kind) (adjacent : site.val = before.val+1)
    (reached : v = (program s.pc).evalInst instructions[before.val]! old)
    (record : site = 102 → 1 + childRetirementBound
      ((program s.pc).evalInst instructions[site.val]! v) .copy ≤ wrapperSiteCharge site.val) :
    1 + childRetirementBound ((program s.pc).evalInst instructions[site.val]! v) kind ≤
      wrapperSiteCharge site.val := by
  cases kind with
  | endpoint => exact fixed_child_charge binding (Or.inl rfl)
  | find => exact fixed_child_charge binding (Or.inr (Or.inl rfl))
  | fits => exact fixed_child_charge binding (Or.inr (Or.inr (Or.inl rfl)))
  | bucket => exact fixed_child_charge binding (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | count => exact fixed_child_charge binding (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  | equal =>
    have only : ∀ i : Site, childAt i = some .equal → i = 18 := by decide
    have eqsite := only site binding
    subst site
    have eqbefore : before = 17 := Fin.ext (by omega)
    subst before
    rw [reached]
    change 1 + childRetirementBound ((program s.pc).evalInst instructions[18]!
      ((program s.pc).evalInst instructions[17]! old)) .equal ≤ wrapperSiteCharge 18
    rw [(fixed_size_call_entry_caps s.pc old).1]
    decide
  | zero =>
    have only : ∀ i : Site, childAt i = some .zero → i = 72 := by decide
    have eqsite := only site binding
    subst site
    have eqbefore : before = 71 := Fin.ext (by omega)
    subst before
    rw [reached]
    change 1 + childRetirementBound ((program s.pc).evalInst instructions[72]!
      ((program s.pc).evalInst instructions[71]! old)) .zero ≤ wrapperSiteCharge 72
    rw [(fixed_size_call_entry_caps s.pc old).2.1]
    decide
  | copy =>
    have only : ∀ i : Site, childAt i = some .copy → i = 86 ∨ i = 90 ∨ i = 94 ∨ i = 102 := by decide
    rcases only site binding with eqsite | eqsite | eqsite | eqsite
    · subst site
      have eqbefore : before = 85 := Fin.ext (by omega)
      subst before
      rw [reached]
      change 1 + childRetirementBound ((program s.pc).evalInst instructions[86]!
        ((program s.pc).evalInst instructions[85]! old)) .copy ≤ wrapperSiteCharge 86
      rw [(fixed_size_call_entry_caps s.pc old).2.2.1]
      decide
    · subst site
      have eqbefore : before = 89 := Fin.ext (by omega)
      subst before
      rw [reached]
      change 1 + childRetirementBound ((program s.pc).evalInst instructions[90]!
        ((program s.pc).evalInst instructions[89]! old)) .copy ≤ wrapperSiteCharge 90
      rw [(fixed_size_call_entry_caps s.pc old).2.2.2.1]
      decide
    · subst site
      have eqbefore : before = 93 := Fin.ext (by omega)
      subst before
      rw [reached]
      change 1 + childRetirementBound ((program s.pc).evalInst instructions[94]!
        ((program s.pc).evalInst instructions[93]! old)) .copy ≤ wrapperSiteCharge 94
      rw [(fixed_size_call_entry_caps s.pc old).2.2.2.2]
      decide
    · exact record eqsite

theorem wrapper_child_has_call_index : ∀ i : Site, (childAt i).isSome = true →
    wrapperCallIndex i.val = true := by decide

theorem wrapper_call_followed_by_noncall : ∀ i : Site, (childAt i).isSome = true →
    wrapperCallIndex (i.val+1) = false := by decide

theorem call_index_of_binding {i : Site} {kind : Child} (binding : childAt i = some kind) :
    wrapperCallIndex i.val = true := by
  apply wrapper_child_has_call_index i
  rw [binding]
  rfl

/-- Every reached call in the forward replay is charged from its actual
predecessor. Only the record-copy charge and restored final LR remain as
reachable-state obligations. -/
theorem native_prefix_uniform_of_record_and_return {s t : State} {events : List Event}
    (entry : Entry s enr) (children : CheckedChildren) (complete : Completed s t events)
    (record : ∀ {v : State} {head : List Event}, Replay s.pc (continuation s) s head v →
      v.pc = sitePC s.pc 102 → 1 + childRetirementBound
        ((program s.pc).evalInst instructions[102]! v) .copy ≤ wrapperSiteCharge 102)
    (last : ∀ {v : State} {head tail : List Event}, Replay s.pc (continuation s) s head v →
      v.pc = sitePC s.pc 110 → Replay s.pc (continuation s) v tail t → tail.length ≤ 1)
    {n : Nat} {u : State}
    (segment : RetiresUntil (program s.pc) (fun st => st.pc = continuation s) n s u) :
    n ≤ 305450 := by
  let Previous (site : Site) (v : State) : Prop := ∀ kind, childAt site = some kind →
    ∃ (before : Site) (old : State), site.val=before.val+1 ∧
      v=(program s.pc).evalInst instructions[before.val]! old
  have go : ∀ fuel : Nat, ∀ (site : Site) {v : State} {head tail : List Event},
      111-site.val ≤ fuel → Previous site v → Replay s.pc (continuation s) s head v →
      v.pc = sitePC s.pc site → Replay s.pc (continuation s) v tail t →
      tail.length ≤ wrapperRemainingCharge site.val := by
    intro fuel
    induction fuel with
    | zero =>
      intro site v head tail measure
      have := site.isLt
      omega
    | succ fuel ih =>
      intro site v head tail measure previous pref here run
      by_cases final : site.val = 110
      · have eqsite : site = 110 := Fin.ext final
        subst site
        have bound := last pref here run
        change tail.length ≤ wrapperRemainingCharge 110
        have charge := of_decide_eq_true (List.all_eq_true.mp wrapper_charge_at_site 110 (by decide))
        have one : 1 ≤ wrapperSiteCharge 110 := by decide
        omega
      · cases binding : childAt site with
        | none =>
          obtain ⟨next,tail',edge,target,step,tailEq,rest⟩ :=
            completed_noncall_step entry run complete.2.1 complete.2.2 here binding final
          have forward := wrapper_edge_increases site.val next.val site.isLt edge
          have nextPrevious : Previous next ((program s.pc).evalInst instructions[site.val]! v) := by
            intro kind bound
            have adjacent := wrapper_call_unique_predecessor site.isLt edge (call_index_of_binding bound)
            exact ⟨site,v,adjacent,rfl⟩
          have remaining := ih next (by omega) nextPrevious (pref.append step) target rest
          have chargeAll := List.all_eq_true.mp wrapper_charge_edges site.val (List.mem_range.mpr site.isLt)
          have charge := of_decide_eq_true (List.all_eq_true.mp chargeAll next.val edge)
          have one : 1 ≤ wrapperSiteCharge site.val := by simp only [wrapperSiteCharge]; omega
          simp only [tailEq,List.length_cons]
          omega
        | some kind =>
          obtain ⟨w,observed,tail',tailEq,step,ready,native,rest⟩ :=
            completed_call_step entry run complete.2.1 here binding
          have linked := native_call_enters_linked_child here binding
          obtain ⟨next,nextVal,edge,target⟩ := callsite_return_successor binding linked.2 native
          have forward := wrapper_edge_increases site.val next.val site.isLt edge
          have nextPrevious : Previous next w := by
            intro k bound
            have isCall := call_index_of_binding bound
            have isNotCall := wrapper_call_followed_by_noncall site (by rw [binding]; rfl)
            rw [nextVal,isNotCall] at isCall
            cases isCall
          have remaining := ih next (by omega) nextPrevious (pref.append step) target rest
          have chargeAll := List.all_eq_true.mp wrapper_charge_edges site.val (List.mem_range.mpr site.isLt)
          have charge := of_decide_eq_true (List.all_eq_true.mp chargeAll next.val edge)
          obtain ⟨before,old,adjacent,reached⟩ := previous kind binding
          have recordBound : site = 102 → 1 + childRetirementBound
              ((program s.pc).evalInst instructions[site.val]! v) .copy ≤ wrapperSiteCharge site.val := by
            intro eqsite
            subst site
            exact record pref here
          have cap := call_charge_from_predecessor binding adjacent reached recordBound
          have observedBound := child_retirement_bound children ready native
          simp only [tailEq,List.length_cons,List.length_append,List.length_map]
          omega
  have initialPrevious : Previous 0 s := by
    intro kind bound
    cases kind <;> contradiction
  have init : s.pc = sitePC s.pc 0 := by simp [sitePC]
  have count := go 111 0 (by decide) initialPrevious (.done s) init complete.1
  change events.length ≤ wrapperRemainingCharge 0 at count
  rw [wrapper_total_charge] at count
  have bounded := native_prefix_budget_from_trace entry children complete n u segment
  omega

/-- A reached common epilogue identifies the actual first native return's
restored RET state and its final single-instruction native segment. -/
theorem native_epilogue_ret_segment {s v u : State} {head : List Event}
    (entry : Entry s enr) (children : CheckedChildren)
    (initial : Replay s.pc (continuation s) s head v)
    (cursor : AfterCursor s 104 v)
    (run : StepsUntil (program s.pc) (fun st => st.pc = continuation s) s u)
    (returned : u.pc = continuation s) :
    ∃ ready, ready.pc = sitePC s.pc 110 ∧ ready.readReg64 .lr = continuation s ∧
      StepsUntil (program s.pc) (fun st => st.pc = continuation s) s ready ∧
      RetiresUntil (program s.pc) (fun st => st.pc = continuation s) 1 ready u := by
  obtain ⟨ready,tail,epilogue,atRet,link,final,last,finalPC⟩ := finish_at_ret entry cursor
  have before := initial.append epilogue
  have finished := before.append last
  obtain ⟨events,executed⟩ := native_first_return_spec entry children run returned
  have equal := Replay.unique entry children finished finalPC executed.completed.1 returned
  have same : final = u := equal.1
  subst final
  have all := finished.events_away entry children
  have firstAway : ∀ e ∈ head++tail, eventPC e ≠ continuation s := by
    intro e member
    exact all e (List.mem_append_left _ member)
  have lastAway : ∀ e ∈ [marked s 110], eventPC e ≠ continuation s := by
    intro e member
    exact all e (List.mem_append_right _ member)
  refine ⟨ready,atRet,link,before.nativeUntil children firstAway,?_⟩
  simpa using last.nativeRetires children lastAway

/-- The variable-length copy charge follows directly from the actual X2
argument at the site-102 BL. -/
theorem record_site_charge_of_argument {s v : State}
    (length : (v.readReg64 .x2).toNat ≤ 300) :
    1 + childRetirementBound ((program s.pc).evalInst instructions[102]! v) .copy ≤
      wrapperSiteCharge 102 := by
  change 1 + (5 * (((program s.pc).evalInst (.bl (-9176#64)) v).readReg64 .x2).toNat + 4) ≤ 1505
  rw [native_bl_preserves_argument _ _ _ 2#5 (by decide)]
  change (v.readReg64 (.gpr 2#5)).toNat ≤ 300 at length
  omega

theorem native_zero_child_segment {s u : State} {i : Nat}
    (entry : Entry s enr) (children : CheckedChildren)
    (run : StepsUntil (program s.pc) (fun st => st.pc = continuation s) s u)
    (returned : u.pc = continuation s)
    (available : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 ≠ 0#64)
    (foreign : (view s).localId ≠ (decodedRecord s enr).id) (new : findIndex s enr = none)
    (allowed : fits (view s) (expectedEndpoint s) (selectedBucket s enr) 0 = true)
    (chosen : chosenSlot s (selectedBucket s enr) = some i) :
    ∃ (v w : State) (n : Nat), n≤1796 ∧
      StepsUntil (program s.pc) (fun st => st.pc = continuation s) s v ∧
      RetiresUntil (program s.pc) (fun st => st.pc = continuation s) n v w ∧
      StepsUntil (program s.pc) (fun st => st.pc = continuation s) w u := by
  obtain ⟨a,epTrace,convert,ep⟩ := convert_endpoint entry children
  obtain ⟨ip4,ip6,udp4,udp6,layout⟩ := entry.endpointFields
  have projected := udp_projection_eq layout
  have value : a.readReg64 .x0 = (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 :=
    congrArg Prod.fst (Except.ok.inj (ep.typed.symm.trans projected))
  have nonzero : a.readReg64 .x0 ≠ 0#64 := value.symm ▸ available
  obtain ⟨b,eqTrace,comparison,self⟩ := compare_local entry children ep nonzero
  have foreign' : (view s).localId ≠ Discv5.LogDistance.ARM64.readNodeId s.mem (enrBase s) := foreign
  obtain ⟨c,routeTrace,routing,phase⟩ := route entry children self foreign'
  obtain ⟨t,events,fitTrace,fitPhase⟩ := new_fit_route entry children phase new
  obtain ⟨z,selectionEvents,selection,selected⟩ := selected_slot entry children fitPhase allowed
  have prepare := zero_setup entry selected chosen
  have initial := (prologue entry).append (convert.append (comparison.append (routing.append
    (fitTrace.append (selection.append prepare)))))
  obtain ⟨w,n,bound,first,child,last⟩ := native_linked_child_segment (site:=72) (kind:=.zero) (limit:=1796)
    entry children run returned initial rfl rfl rfl (Nat.le_refl _)
  exact ⟨zeroLinked s z i,w,n,bound,first,child,last⟩

/-- The missing-endpoint route reaches the common epilogue in every actual
native first-return execution. -/
theorem native_missing_endpoint_ret_segment {s u : State}
    (entry : Entry s enr) (children : CheckedChildren)
    (run : StepsUntil (program s.pc) (fun st => st.pc = continuation s) s u)
    (returned : u.pc = continuation s)
    (missing : ∃ ep, udpProjection enr = .ok (0#64,ep)) :
    ∃ ready, ready.pc = sitePC s.pc 110 ∧ ready.readReg64 .lr = continuation s ∧
      StepsUntil (program s.pc) (fun st => st.pc = continuation s) s ready ∧
      RetiresUntil (program s.pc) (fun st => st.pc = continuation s) 1 ready u := by
  obtain ⟨v,trace,first,phase⟩ := convert_endpoint entry children
  obtain ⟨ep,unknown⟩ := missing
  have result : v.readReg64 .x0 = 0#64 :=
    congrArg Prod.fst (Except.ok.inj (phase.typed.symm.trans unknown))
  let w := v.setPC (sitePC s.pc 104)
  have step : (program s.pc).evalInst instructions[13]! v = w := by
    change (if v.readReg64 .x0 == 0#64 then v.setPC (v.pc+364#64) else v.advancePC) = _
    rw [if_pos (beq_iff_eq.mpr result),phase.cursor.pc,site_edge _ 13 104 364#64 (by decide)]
  have branch : Replay s.pc (continuation s) v [marked s 13] w := by
    have trace := retire_inside entry 13 phase.cursor.image phase.cursor.running phase.cursor.pc step
    change Replay s.pc (continuation s) v [.caller ⟨v.pc,none,none⟩] w at trace
    rwa [phase.cursor.pc] at trace
  have cursor : AfterCursor s 104 w := ⟨rfl,phase.cursor.running,phase.saved,phase.sp⟩
  exact native_epilogue_ret_segment entry children ((prologue entry).append (first.append branch)) cursor run returned

/-- A local-node rejection reaches the restored RET on every actual first return. -/
theorem native_local_node_ret_segment {s u : State}
    (entry : Entry s enr) (children : CheckedChildren)
    (run : StepsUntil (program s.pc) (fun st => st.pc = continuation s) s u)
    (returned : u.pc = continuation s)
    (available : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 ≠ 0#64)
    (localNode : (view s).localId = (decodedRecord s enr).id) :
    ∃ ready, ready.pc = sitePC s.pc 110 ∧ ready.readReg64 .lr = continuation s ∧
      StepsUntil (program s.pc) (fun st => st.pc = continuation s) s ready ∧
      RetiresUntil (program s.pc) (fun st => st.pc = continuation s) 1 ready u := by
  obtain ⟨a,epTrace,convert,ep⟩ := convert_endpoint entry children
  obtain ⟨ip4,ip6,udp4,udp6,layout⟩ := entry.endpointFields
  have projected := udp_projection_eq layout
  have value : a.readReg64 .x0 = (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 :=
    congrArg Prod.fst (Except.ok.inj (ep.typed.symm.trans projected))
  have nonzero : a.readReg64 .x0 ≠ 0#64 := value.symm ▸ available
  obtain ⟨b,eqTrace,comparison,self⟩ := compare_local entry children ep nonzero
  have localId : (view s).localId = Discv5.LogDistance.ARM64.readNodeId s.mem (enrBase s) := localNode
  have hit : b.readReg64 .x0 ≠ 0#64 := by
    rw [self.result,self.identityStable,if_pos localId]
    decide
  obtain ⟨checking,cursor⟩ := self_test entry self
  rw [if_neg hit] at cursor
  have saved : AfterCursor s 104 (afterSelfTest s b) :=
    ⟨cursor.pc,cursor.running,self.saved,self.sp⟩
  exact native_epilogue_ret_segment entry children
    ((prologue entry).append (convert.append (comparison.append checking))) saved run returned

/-- Every native prefix of the missing-endpoint route retires at most 44
instructions, including the actual bounded endpoint child trace. -/
theorem native_missing_endpoint_prefix_bound {s u : State} {n : Nat}
    (entry : Entry s enr) (children : CheckedChildren)
    (missing : ∃ ep, udpProjection enr = .ok (0#64,ep))
    (segment : RetiresUntil (program s.pc) (fun st => st.pc = continuation s) n s u) : n ≤ 44 := by
  obtain ⟨v,trace,first,phase,traceBound⟩ := convert_endpoint_bounded entry children
  obtain ⟨ep,unknown⟩ := missing
  have result : v.readReg64 .x0 = 0#64 :=
    congrArg Prod.fst (Except.ok.inj (phase.typed.symm.trans unknown))
  let w := v.setPC (sitePC s.pc 104)
  have step : (program s.pc).evalInst instructions[13]! v = w := by
    change (if v.readReg64 .x0 == 0#64 then v.setPC (v.pc+364#64) else v.advancePC) = _
    rw [if_pos (beq_iff_eq.mpr result),phase.cursor.pc,site_edge _ 13 104 364#64 (by decide)]
  have branch : Replay s.pc (continuation s) v [marked s 13] w := by
    have replay := retire_inside entry 13 phase.cursor.image phase.cursor.running phase.cursor.pc step
    change Replay s.pc (continuation s) v [.caller ⟨v.pc,none,none⟩] w at replay
    rwa [phase.cursor.pc] at replay
  have cursor : AfterCursor s 104 w := ⟨rfl,phase.cursor.running,phase.saved,phase.sp⟩
  obtain ⟨t,tail,pc,sp,live,memory,code,abi,thread,symbols⟩ := finish entry cursor
  have complete : Completed s t (setupEvents s ++
      (([7,8,9,10,11,12].map (marked s) ++ trace.map (Event.child .endpoint)) ++
        ([marked s 13] ++ finishTrace s))) :=
    ⟨(prologue entry).append (first.append (branch.append tail)),pc,live⟩
  have bound := native_prefix_budget_from_trace entry children complete n u segment
  simp [setupEvents,saveEvents,finishTrace,restoreTrace] at bound
  omega

/-- Every native prefix of the local-node rejection path retires at most 281
instructions, including both actual bounded endpoint and equality traces. -/
theorem native_local_node_prefix_bound {s u : State} {n : Nat}
    (entry : Entry s enr) (children : CheckedChildren)
    (available : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 ≠ 0#64)
    (localNode : (view s).localId = (decodedRecord s enr).id)
    (segment : RetiresUntil (program s.pc) (fun st => st.pc = continuation s) n s u) : n ≤ 281 := by
  obtain ⟨a,epTrace,convert,ep,epBound⟩ := convert_endpoint_bounded entry children
  obtain ⟨ip4,ip6,udp4,udp6,layout⟩ := entry.endpointFields
  have projected := udp_projection_eq layout
  have value : a.readReg64 .x0 = (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 :=
    congrArg Prod.fst (Except.ok.inj (ep.typed.symm.trans projected))
  have nonzero : a.readReg64 .x0 ≠ 0#64 := value.symm ▸ available
  obtain ⟨b,eqTrace,comparison,self,eqBound⟩ := compare_local_bounded entry children ep nonzero
  have localId : (view s).localId = Discv5.LogDistance.ARM64.readNodeId s.mem (enrBase s) := localNode
  have hit : b.readReg64 .x0 ≠ 0#64 := by
    rw [self.result,self.identityStable,if_pos localId]
    decide
  obtain ⟨checking,cursor⟩ := self_test entry self
  rw [if_neg hit] at cursor
  have saved : AfterCursor s 104 (afterSelfTest s b) :=
    ⟨cursor.pc,cursor.running,self.saved,self.sp⟩
  obtain ⟨t,tail,pc,sp,live,memory,code,abi,thread,symbols⟩ := finish entry saved
  have complete : Completed s t (setupEvents s ++
      (([7,8,9,10,11,12].map (marked s) ++ epTrace.map (Event.child .endpoint)) ++
       ((equalEvents s ++ eqTrace.map (Event.child .equal)) ++
        (([19,20,21].map (marked s)) ++ finishTrace s)))) :=
    ⟨(prologue entry).append (convert.append (comparison.append (checking.append tail))),pc,live⟩
  have bound := native_prefix_budget_from_trace entry children complete n u segment
  simp [setupEvents,saveEvents,equalEvents,finishTrace,restoreTrace] at bound
  omega

/-- Every prefix of a stale existing-node route is bounded, including the
actual endpoint, equality, and node-search child traces. -/
theorem native_stale_node_prefix_bound {s u : State} {n i : Nat}
    (entry : Entry s enr) (children : CheckedChildren)
    (available : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 ≠ 0#64)
    (foreign : (view s).localId ≠ (decodedRecord s enr).id)
    (known : findIndex s enr = some i)
    (stale : enr.seq.toNat ≤ ((view s).slots i).sequence.toNat)
    (segment : RetiresUntil (program s.pc) (fun st => st.pc = continuation s) n s u) : n ≤ 105948 := by
  obtain ⟨a,epTrace,convert,ep,epBound⟩ := convert_endpoint_bounded entry children
  obtain ⟨ip4,ip6,udp4,udp6,layout⟩ := entry.endpointFields
  have projected := udp_projection_eq layout
  have value : a.readReg64 .x0 = (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 :=
    congrArg Prod.fst (Except.ok.inj (ep.typed.symm.trans projected))
  have nonzero : a.readReg64 .x0 ≠ 0#64 := value.symm ▸ available
  obtain ⟨b,eqTrace,comparison,self,eqBound⟩ := compare_local_bounded entry children ep nonzero
  have foreign' : (view s).localId ≠ Discv5.LogDistance.ARM64.readNodeId s.mem (enrBase s) := foreign
  obtain ⟨c,routeEvents,routing,phase,routeBound⟩ := route_bounded entry children self foreign'
  obtain ⟨compared,at30⟩ := known_cmp entry phase known
  have width : (incomingSequence enr).toNat = enr.seq.toNat := by
    unfold incomingSequence
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
    exact enr.seq.toBitVec.isLt
  have test : ConditionHolds .LS (knownCmp s c enr i).pstate = true := by
    change ConditionHolds .LS (Discv5.Model.Closer.ARM64.compareFlags
      (incomingSequence enr) ((view s).slots i).sequence) = true
    rw [cmp_ls,width,decide_eq_true stale]
  obtain ⟨branch,at104⟩ := at30.conditional (j:=104) entry .LS 296#64 true rfl test (by decide)
  let v := (knownCmp s c enr i).setPC (sitePC s.pc 104)
  have saved : AfterCursor s 104 v := ⟨at104.pc,at104.running,phase.saved,phase.sp⟩
  obtain ⟨t,tail,pc,sp,live,memory,code,abi,thread,symbols⟩ := finish entry saved
  have complete : Completed s t (setupEvents s ++
      (([7,8,9,10,11,12].map (marked s) ++ epTrace.map (Event.child .endpoint)) ++
       ((equalEvents s ++ eqTrace.map (Event.child .equal)) ++
        (routeEvents ++ (knownTrace s i ++ ([marked s 30] ++ finishTrace s)))))) :=
    ⟨(prologue entry).append (convert.append (comparison.append (routing.append
      (compared.append (branch.append tail))))),pc,live⟩
  have bound := native_prefix_budget_from_trace entry children complete n u segment
  simp [setupEvents,saveEvents,equalEvents,knownTrace,finishTrace,restoreTrace] at bound
  omega

/-- Every prefix of a fresh existing-node route denied by IP-fit is bounded,
including the actual search and IP-fit child traces. -/
theorem native_known_denied_prefix_bound {s u : State} {n i : Nat}
    (entry : Entry s enr) (children : CheckedChildren)
    (available : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 ≠ 0#64)
    (foreign : (view s).localId ≠ (decodedRecord s enr).id)
    (known : findIndex s enr = some i)
    (fresh : ((view s).slots i).sequence.toNat < enr.seq.toNat)
    (denied : knownPermitted s i = false)
    (segment : RetiresUntil (program s.pc) (fun st => st.pc = continuation s) n s u) : n ≤ 196221 := by
  obtain ⟨a,epTrace,convert,ep,epBound⟩ := convert_endpoint_bounded entry children
  obtain ⟨ip4,ip6,udp4,udp6,layout⟩ := entry.endpointFields
  have projected := udp_projection_eq layout
  have value : a.readReg64 .x0 = (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 :=
    congrArg Prod.fst (Except.ok.inj (ep.typed.symm.trans projected))
  have nonzero : a.readReg64 .x0 ≠ 0#64 := value.symm ▸ available
  obtain ⟨b,eqTrace,comparison,self,eqBound⟩ := compare_local_bounded entry children ep nonzero
  have foreign' : (view s).localId ≠ Discv5.LogDistance.ARM64.readNodeId s.mem (enrBase s) := foreign
  obtain ⟨c,routeEvents,routing,phase,routeBound⟩ := route_bounded entry children self foreign'
  obtain ⟨v,fitEvents,fitTrace,fitPhase,fitBound⟩ := known_fit_route_bounded entry children phase known fresh
  have atReturn := fitPhase.cursor
  change Cursor s (if knownPermitted s i then 83 else 104) v at atReturn
  simp only [denied,Bool.false_eq_true,if_false] at atReturn
  have saved : AfterCursor s 104 v := ⟨atReturn.pc,atReturn.running,fitPhase.saved,fitPhase.sp⟩
  obtain ⟨t,tail,pc,sp,live,memory,code,abi,thread,symbols⟩ := finish entry saved
  have complete : Completed s t (setupEvents s ++
      (([7,8,9,10,11,12].map (marked s) ++ epTrace.map (Event.child .endpoint)) ++
       ((equalEvents s ++ eqTrace.map (Event.child .equal)) ++
        (routeEvents ++ (fitEvents ++ finishTrace s))))) :=
    ⟨(prologue entry).append (convert.append (comparison.append (routing.append
      (fitTrace.append tail)))),pc,live⟩
  have bound := native_prefix_budget_from_trace entry children complete n u segment
  simp [setupEvents,saveEvents,equalEvents,finishTrace,restoreTrace] at bound
  omega

theorem native_known_refresh_prefix_bound {s u : State} {n i : Nat}
    (entry : Entry s enr) (children : CheckedChildren)
    (available : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 ≠ 0#64)
    (foreign : (view s).localId ≠ (decodedRecord s enr).id)
    (known : findIndex s enr = some i)
    (fresh : ((view s).slots i).sequence.toNat < enr.seq.toNat)
    (allowed : knownPermitted s i = true)
    (segment : RetiresUntil (program s.pc) (fun st => st.pc = continuation s) n s u) : n ≤ 198243 := by
  obtain ⟨a,epTrace,convert,ep,epBound⟩ := convert_endpoint_bounded entry children
  obtain ⟨ip4,ip6,udp4,udp6,layout⟩ := entry.endpointFields
  have projected := udp_projection_eq layout
  have value : a.readReg64 .x0 = (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 :=
    congrArg Prod.fst (Except.ok.inj (ep.typed.symm.trans projected))
  have nonzero : a.readReg64 .x0 ≠ 0#64 := value.symm ▸ available
  obtain ⟨b,eqTrace,comparison,self,eqBound⟩ := compare_local_bounded entry children ep nonzero
  have foreign' : (view s).localId ≠ Discv5.LogDistance.ARM64.readNodeId s.mem (enrBase s) := foreign
  obtain ⟨c,routeEvents,routing,phase,routeBound⟩ := route_bounded entry children self foreign'
  obtain ⟨v,fitEvents,fitTrace,fitPhase,fitBound⟩ := known_fit_route_bounded entry children phase known fresh
  have fit : i<442 := find_in_range (table:=(view s)) (record:=decodedRecord s enr) known
  obtain ⟨t,commitEvents,commit,pc,live,value,memory,frame,sp,abi,w,head,tail,split,first,last,setup,commitBound⟩ :=
    commit_record_prepared_bounded entry children fit (known_commit fitPhase allowed)
  have complete : Completed s t (setupEvents s ++
      (([7,8,9,10,11,12].map (marked s) ++ epTrace.map (Event.child .endpoint)) ++
       ((equalEvents s ++ eqTrace.map (Event.child .equal)) ++
        (routeEvents ++ (fitEvents ++ commitEvents))))) :=
    ⟨(prologue entry).append (convert.append (comparison.append (routing.append
      (fitTrace.append commit)))),pc,live⟩
  have bound := native_prefix_budget_from_trace entry children complete n u segment
  simp [setupEvents,saveEvents,equalEvents] at bound
  omega

theorem native_new_denied_prefix_bound {s u : State} {n : Nat}
    (entry : Entry s enr) (children : CheckedChildren)
    (available : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 ≠ 0#64)
    (foreign : (view s).localId ≠ (decodedRecord s enr).id)
    (new : findIndex s enr = none)
    (denied : fits (view s) (expectedEndpoint s) (selectedBucket s enr) 0 = false)
    (segment : RetiresUntil (program s.pc) (fun st => st.pc = continuation s) n s u) : n ≤ 196276 := by
  obtain ⟨a,epTrace,convert,ep,epBound⟩ := convert_endpoint_bounded entry children
  obtain ⟨ip4,ip6,udp4,udp6,layout⟩ := entry.endpointFields
  have projected := udp_projection_eq layout
  have value : a.readReg64 .x0 = (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 :=
    congrArg Prod.fst (Except.ok.inj (ep.typed.symm.trans projected))
  have nonzero : a.readReg64 .x0 ≠ 0#64 := value.symm ▸ available
  obtain ⟨b,eqTrace,comparison,self,eqBound⟩ := compare_local_bounded entry children ep nonzero
  have foreign' : (view s).localId ≠ Discv5.LogDistance.ARM64.readNodeId s.mem (enrBase s) := foreign
  obtain ⟨c,routeEvents,routing,phase,routeBound⟩ := route_bounded entry children self foreign'
  obtain ⟨v,fitEvents,fitTrace,fitPhase,fitBound⟩ := new_fit_route_bounded entry children phase new
  have atReturn := fitPhase.cursor
  simp only [denied,Bool.false_eq_true,if_false] at atReturn
  have saved : AfterCursor s 104 v := ⟨atReturn.pc,atReturn.running,fitPhase.saved,fitPhase.sp⟩
  obtain ⟨t,tail,pc,sp,live,memory,code,abi,thread,symbols⟩ := finish entry saved
  have complete : Completed s t (setupEvents s ++
      (([7,8,9,10,11,12].map (marked s) ++ epTrace.map (Event.child .endpoint)) ++
       ((equalEvents s ++ eqTrace.map (Event.child .equal)) ++
        (routeEvents ++ (fitEvents ++ finishTrace s))))) :=
    ⟨(prologue entry).append (convert.append (comparison.append (routing.append
      (fitTrace.append tail)))),pc,live⟩
  have bound := native_prefix_budget_from_trace entry children complete n u segment
  simp [setupEvents,saveEvents,equalEvents,finishTrace,restoreTrace] at bound
  omega

theorem native_no_slot_prefix_bound {s u : State} {n : Nat}
    (entry : Entry s enr) (children : CheckedChildren)
    (available : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 ≠ 0#64)
    (foreign : (view s).localId ≠ (decodedRecord s enr).id)
    (new : findIndex s enr = none)
    (allowed : fits (view s) (expectedEndpoint s) (selectedBucket s enr) 0 = true)
    (absent : chosenSlot s (selectedBucket s enr) = none)
    (segment : RetiresUntil (program s.pc) (fun st => st.pc = continuation s) n s u) : n ≤ 211340 := by
  obtain ⟨a,epTrace,convert,ep,epBound⟩ := convert_endpoint_bounded entry children
  obtain ⟨ip4,ip6,udp4,udp6,layout⟩ := entry.endpointFields
  have projected := udp_projection_eq layout
  have value : a.readReg64 .x0 = (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 :=
    congrArg Prod.fst (Except.ok.inj (ep.typed.symm.trans projected))
  have nonzero : a.readReg64 .x0 ≠ 0#64 := value.symm ▸ available
  obtain ⟨b,eqTrace,comparison,self,eqBound⟩ := compare_local_bounded entry children ep nonzero
  have foreign' : (view s).localId ≠ Discv5.LogDistance.ARM64.readNodeId s.mem (enrBase s) := foreign
  obtain ⟨c,routeEvents,routing,phase,routeBound⟩ := route_bounded entry children self foreign'
  obtain ⟨v,fitEvents,fitTrace,fitPhase,fitBound⟩ := new_fit_route_bounded entry children phase new
  obtain ⟨w,selectionEvents,selection,selected,selectionBound⟩ := selected_slot_bounded entry children fitPhase allowed
  obtain ⟨test,atReturn⟩ := select_test entry selected
  rw [if_pos absent] at test atReturn
  let ready := (Discv5.Model.NodeCount.ARM64.writeAt w 0 0#64 (sitePC s.pc 69)).setPC (sitePC s.pc 104)
  have saved : AfterCursor s 104 ready := ⟨atReturn.pc,atReturn.running,selected.saved,selected.sp⟩
  obtain ⟨t,tail,pc,sp,live,memory,code,abi,thread,symbols⟩ := finish entry saved
  have complete : Completed s t (setupEvents s ++
      (([7,8,9,10,11,12].map (marked s) ++ epTrace.map (Event.child .endpoint)) ++
       ((equalEvents s ++ eqTrace.map (Event.child .equal)) ++
        (routeEvents ++ (fitEvents ++ (selectionEvents ++ (([68,69].map (marked s)) ++ finishTrace s))))))) :=
    ⟨(prologue entry).append (convert.append (comparison.append (routing.append
      (fitTrace.append (selection.append (test.append tail)))))),pc,live⟩
  have bound := native_prefix_budget_from_trace entry children complete n u segment
  simp [setupEvents,saveEvents,equalEvents,finishTrace,restoreTrace] at bound
  omega

theorem native_new_install_prefix_bound {s u : State} {n i : Nat}
    (entry : Entry s enr) (children : CheckedChildren)
    (available : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 ≠ 0#64)
    (foreign : (view s).localId ≠ (decodedRecord s enr).id)
    (new : findIndex s enr = none)
    (allowed : fits (view s) (expectedEndpoint s) (selectedBucket s enr) 0 = true)
    (chosen : chosenSlot s (selectedBucket s enr) = some i)
    (segment : RetiresUntil (program s.pc) (fun st => st.pc = continuation s) n s u) : n ≤ 215171 := by
  obtain ⟨a,epTrace,convert,ep,epBound⟩ := convert_endpoint_bounded entry children
  obtain ⟨ip4,ip6,udp4,udp6,layout⟩ := entry.endpointFields
  have projected := udp_projection_eq layout
  have value : a.readReg64 .x0 = (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 :=
    congrArg Prod.fst (Except.ok.inj (ep.typed.symm.trans projected))
  have nonzero : a.readReg64 .x0 ≠ 0#64 := value.symm ▸ available
  obtain ⟨b,eqTrace,comparison,self,eqBound⟩ := compare_local_bounded entry children ep nonzero
  have foreign' : (view s).localId ≠ Discv5.LogDistance.ARM64.readNodeId s.mem (enrBase s) := foreign
  obtain ⟨c,routeEvents,routing,phase,routeBound⟩ := route_bounded entry children self foreign'
  obtain ⟨v,fitEvents,fitTrace,fitPhase,fitBound⟩ := new_fit_route_bounded entry children phase new
  obtain ⟨w,selectionEvents,selection,selected,selectionBound⟩ := selected_slot_bounded entry children fitPhase allowed
  obtain ⟨x,installEvents,install,ready,installMemory,installBound⟩ :=
    install_ready_bounded entry children selected chosen
  have fit : i<442 := chosen_in_range chosen
  obtain ⟨t,commitEvents,commit,pc,live,value,memory,frame,sp,abi,z,head,tail,split,first,last,setup,commitBound⟩ :=
    commit_record_prepared_bounded entry children fit ready
  have complete : Completed s t (setupEvents s ++
      (([7,8,9,10,11,12].map (marked s) ++ epTrace.map (Event.child .endpoint)) ++
       ((equalEvents s ++ eqTrace.map (Event.child .equal)) ++
        (routeEvents ++ (fitEvents ++ (selectionEvents ++ (installEvents ++ commitEvents))))))) :=
    ⟨(prologue entry).append (convert.append (comparison.append (routing.append
      (fitTrace.append (selection.append (install.append commit)))))),pc,live⟩
  have bound := native_prefix_budget_from_trace entry children complete n u segment
  simp [setupEvents,saveEvents,equalEvents] at bound
  omega

/-- Every actual native retirement prefix fits one concrete uniform bound;
all child calls are counted on the applicable complete routing path. -/
theorem native_uniform_prefix_bound {s u : State} {n : Nat}
    (entry : Entry s enr) (children : CheckedChildren)
    (segment : RetiresUntil (program s.pc) (fun st => st.pc = continuation s) n s u) :
    n ≤ 215171 := by
  by_cases missing : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 = 0#64
  · obtain ⟨ip4,ip6,udp4,udp6,layout⟩ := entry.endpointFields
    have projected := udp_projection_eq layout
    have absent : ∃ ep, udpProjection enr = .ok (0#64,ep) := by
      refine ⟨(Discv5.ENREndpoint.reference
        (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).2,?_⟩
      rw [projected]
      exact congrArg Except.ok (Prod.ext missing rfl)
    have bound := native_missing_endpoint_prefix_bound entry children absent segment
    omega
  · by_cases localNode : (view s).localId = (decodedRecord s enr).id
    · have bound := native_local_node_prefix_bound entry children missing localNode segment
      omega
    · cases found : findIndex s enr with
      | none =>
        cases admit : fits (view s) (expectedEndpoint s) (selectedBucket s enr) 0 with
        | false =>
          have bound := native_new_denied_prefix_bound entry children missing localNode found admit segment
          omega
        | true =>
          cases pick : chosenSlot s (selectedBucket s enr) with
          | none =>
            have bound := native_no_slot_prefix_bound entry children missing localNode found admit pick segment
            omega
          | some i =>
            have bound := native_new_install_prefix_bound entry children missing localNode found admit pick segment
            omega
      | some i =>
        by_cases fresh : ((view s).slots i).sequence.toNat < enr.seq.toNat
        · cases allowed : knownPermitted s i with
          | false =>
            have bound := native_known_denied_prefix_bound entry children missing localNode found fresh allowed segment
            omega
          | true =>
            have bound := native_known_refresh_prefix_bound entry children missing localNode found fresh allowed segment
            omega
        · have stale : enr.seq.toNat ≤ ((view s).slots i).sequence.toNat := by omega
          have bound := native_stale_node_prefix_bound entry children missing localNode found stale segment
          omega

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- A deterministic native prefix has an exact retirement-counted suffix
inside any execution that has reached its first return. -/
theorem retires_prefix_suffix {base stop : Address} {s u t : State} {n total : Nat}
    (finished : RetiresUntil (program base) (fun st => st.pc = stop) total s t)
    (atStop : t.pc = stop)
    (segment : RetiresUntil (program base) (fun st => st.pc = stop) n s u) :
    ∃ remaining, n + remaining = total ∧
      RetiresUntil (program base) (fun st => st.pc = stop) remaining u t := by
  induction finished generalizing n u with
  | done =>
    cases segment with
    | done => exact ⟨0, rfl, .done _⟩
    | next away => exact (away atStop).elim
  | @next k a b t away first rest ih =>
    cases segment with
    | done => exact ⟨k+1, by omega, .next away first rest⟩
    | @next j a c u _ second more =>
      cases step_unique base first second
      obtain ⟨remaining, eq, suffix⟩ := ih atStop more
      exact ⟨remaining, by omega, suffix⟩

/-- The actual first return and the continuation of every native retirement
prefix fit within the same concrete total bound. -/
theorem native_bounded_return_and_progress {s : State}
    (entry : Entry s enr) (children : CheckedChildren) :
    ∃ t events, Executed s t enr events ∧
      RetiresUntil (program s.pc) (fun st => st.pc = continuation s) events.length s t ∧
      events.length ≤ 215171 ∧
      ∀ n u, RetiresUntil (program s.pc) (fun st => st.pc = continuation s) n s u →
        ∃ remaining, n + remaining ≤ 215171 ∧
          RetiresUntil (program s.pc) (fun st => st.pc = continuation s) remaining u t := by
  obtain ⟨t,events,executed⟩ := execute entry children
  have finished := completed_native_retires entry children executed.completed
  have bound := native_uniform_prefix_bound entry children finished
  refine ⟨t,events,executed,finished,bound,?_⟩
  intro n u segment
  obtain ⟨remaining,eq,suffix⟩ := retires_prefix_suffix finished executed.completed.2.1 segment
  exact ⟨remaining,eq ▸ bound,suffix⟩

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- Every write retired by either actual IP-admission call is inside the
caller's declared 224-byte stack loan, including nested leaf calls. -/
theorem fits_child_writes_in_stack {s v t : State} {site : Site}
    {events : List Discv5.IPFits.ARM64.Access}
    (entry : Entry s enr) (children : CheckedChildren)
    (setup : FitsSetup s v enr site)
    (completed : Discv5.IPFits.ARM64.Completed v t events) :
    ∀ event ∈ events, ∀ a width, event.write = some (a,width) →
      ∀ i < width, (stack s).Contains (a+BitVec.ofNat 64 i) := by
  intro event member a width write i within
  have granted := (children.fits.memorySafety v t events (fits_entry entry setup) completed).1 event member
  have inChild := (granted.2.2 a width write).2 i within
  have base : Discv5.IPFits.ARM64.stack v = ⟨(stack s).base,96⟩ := by
    unfold Discv5.IPFits.ARM64.stack
    rw [child_stack_base setup.sp]
  rw [base] at inChild
  exact child_stack_contains inChild

/-- Every write retired by the actual find call, including its nested byte
comparisons, is inside the caller's declared stack loan. -/
theorem find_child_writes_in_stack {s u t : State}
    {events : List Discv5.NodeFind.ARM64.Access}
    (entry : Entry s enr) (children : CheckedChildren) (phase : SelfPhase s u enr)
    (completed : Discv5.NodeFind.ARM64.Completed (findLinked s u) t events) :
    ∀ event ∈ events, ∀ a width, event.write = some (a,width) →
      ∀ i < width, (stack s).Contains (a+BitVec.ofNat 64 i) := by
  intro event member a width write i within
  have granted := (children.find.memorySafety (findLinked s u) t events (find_entry entry phase) completed).1 event member
  have inChild := (granted.2.2.2 a width write).2 i within
  have base : Discv5.NodeFind.ARM64.stack (findLinked s u) = ⟨(stack s).base,96⟩ := by
    unfold Discv5.NodeFind.ARM64.stack
    rw [child_stack_base (show (findLinked s u).sp = privateSP s from phase.sp)]
  rw [base] at inChild
  exact child_stack_contains inChild

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- The actual bucket call and nested distance calculation write only in the
caller's declared stack loan. -/
theorem bucket_child_writes_in_stack {s u t : State}
    {events : List Discv5.Bucket.ARM64.Access}
    (entry : Entry s enr) (children : CheckedChildren) (phase : RoutePhase s u enr)
    (completed : Discv5.Bucket.ARM64.Completed (bucketLinked s u) t events) :
    ∀ event ∈ events, ∀ a width, event.write = some (a,width) →
      ∀ i < width, (stack s).Contains (a+BitVec.ofNat 64 i) := by
  intro event member a width write i within
  have granted := (children.bucket.memorySafety (bucketLinked s u) t events (bucket_entry entry phase) completed).1 event member
  have inChild := (granted.2.2.2 a width write).2 i within
  have base : Discv5.Bucket.ARM64.stack (bucketLinked s u) = ⟨(stack s).base,96⟩ := by
    unfold Discv5.Bucket.ARM64.stack
    rw [child_stack_base (show (bucketLinked s u).sp = privateSP s from phase.sp)]
  rw [base] at inChild
  exact child_stack_contains inChild

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

private theorem piece_contains_parent (r : Region) (valid : r.Valid) {off width : Nat}
    (fit : off+width ≤ r.size) {a : Address}
    (inside : (Discv5.EntrySet.ARM64.piece r off width).Contains a) : r.Contains a :=
  Discv5.EntrySet.ARM64.within_piece r valid fit (contains_within inside)

/-- Every read made by the actual find call and its nested comparisons lies
within one of the caller's declared input, table, or stack loans. -/
theorem find_child_reads_in_loans {s u t : State}
    {events : List Discv5.NodeFind.ARM64.Access}
    (entry : Entry s enr) (children : CheckedChildren) (phase : SelfPhase s u enr)
    (completed : Discv5.NodeFind.ARM64.Completed (findLinked s u) t events) :
    ∀ event ∈ events, ∀ a width, event.read = some (a,width) →
      ∀ i < width, ∃ r ∈ readRegions s, r.Contains (a+BitVec.ofNat 64 i) := by
  intro event member a width read i within
  have granted := (children.find.memorySafety (findLinked s u) t events (find_entry entry phase) completed).1 event member
  have inside := (granted.2.2.1 a width read).2 i within
  rcases inside with context | needle | table | childStack
  · refine ⟨scratch s,by simp [readRegions],?_⟩
    change (Discv5.EntrySet.ARM64.piece (scratch s) 8 8).Contains _ at context
    exact piece_contains_parent _ (entry.readValid _ (by simp [readRegions])) (by change 8+8≤32; decide) context
  · refine ⟨enrInput s,by simp [readRegions],?_⟩
    change (Region.mk (enrBase s) 32).Contains _ at needle
    have needlePiece : (Discv5.EntrySet.ARM64.piece (enrInput s) 0 32).Contains (a+BitVec.ofNat 64 i) := by
      simpa [Discv5.EntrySet.ARM64.piece,enrInput] using needle
    exact piece_contains_parent _ (entry.readValid _ (by simp [readRegions])) (by change 0+32≤128; decide) needlePiece
  · refine ⟨tableLoan s,by simp [readRegions],?_⟩
    have eq : Discv5.NodeFind.ARM64.tableLoan (findLinked s u) = tableLoan s := by
      unfold Discv5.NodeFind.ARM64.tableLoan
      rw [find_table entry phase]
      rfl
    exact eq ▸ table
  · refine ⟨stack s,by simp [readRegions],?_⟩
    have eq : Discv5.NodeFind.ARM64.stack (findLinked s u) = ⟨(stack s).base,96⟩ := by
      unfold Discv5.NodeFind.ARM64.stack
      rw [child_stack_base (show (findLinked s u).sp = privateSP s from phase.sp)]
    rw [eq] at childStack
    exact child_stack_contains childStack

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- Each read in an actual IP-admission trace, including nested IP and prefix
checks, is inside the caller's declared data loans. -/
theorem fits_child_reads_in_loans {s v t : State} {site : Site}
    {events : List Discv5.IPFits.ARM64.Access}
    (entry : Entry s enr) (children : CheckedChildren) (setup : FitsSetup s v enr site)
    (completed : Discv5.IPFits.ARM64.Completed v t events) :
    ∀ event ∈ events, ∀ a width, event.read = some (a,width) →
      ∀ i < width, ∃ r ∈ readRegions s, r.Contains (a+BitVec.ofNat 64 i) := by
  intro event member a width read i within
  have granted := (children.fits.memorySafety v t events (fits_entry entry setup) completed).1 event member
  have inside := (granted.2.1 a width read).2
  rcases inside with context | candidate | policy | table | childStack
  · refine ⟨scratch s,by simp [readRegions],?_⟩
    have eq : Discv5.IPFits.ARM64.contextLoan v = Discv5.EntrySet.ARM64.piece (scratch s) 8 8 := by
      simp [Discv5.IPFits.ARM64.contextLoan,Discv5.IPFits.ARM64.context,setup.context,
        Discv5.EntrySet.ARM64.piece,scratch]
    rw [eq] at context
    exact piece_contains_parent _ (entry.readValid _ (by simp [readRegions])) (by change 8+8≤32; decide) (context i within)
  · refine ⟨stack s,by simp [readRegions],?_⟩
    have eq : Discv5.IPFits.ARM64.candidateLoan v = Discv5.EntrySet.ARM64.piece (endpointSpill s) 8 24 := by
      simp [Discv5.IPFits.ARM64.candidateLoan,Discv5.IPFits.ARM64.candidateBase,setup.candidate,
        Discv5.EntrySet.ARM64.piece,endpointSpill]
    rw [eq] at candidate
    apply endpoint_in_stack entry
    exact piece_contains_parent _ (endpoint_spill_valid entry) (by change 8+24≤32; decide) (candidate i within)
  · refine ⟨stateHeader s,by simp [readRegions],?_⟩
    have eq : Discv5.IPFits.ARM64.policyLoan v = Discv5.EntrySet.ARM64.piece (stateHeader s) 2056 40 := by
      simp [Discv5.IPFits.ARM64.policyLoan,fits_stateBase entry setup,
        Discv5.EntrySet.ARM64.piece,stateHeader]
    rw [eq] at policy
    exact piece_contains_parent _ (entry.readValid _ (by simp [readRegions])) (by change 2056+40≤2096; decide) (policy i within)
  · refine ⟨tableLoan s,by simp [readRegions],?_⟩
    have eq : Discv5.IPFits.ARM64.tableLoan v = tableLoan s := by
      simp [Discv5.IPFits.ARM64.tableLoan,Discv5.IPFits.ARM64.tableBase,fits_stateBase entry setup,
        tableLoan,tableBase,Discv5.IPFits.ARM64.slots,Discv5.IPFits.ARM64.stride]
    rw [eq] at table
    exact table i within
  · refine ⟨stack s,by simp [readRegions],?_⟩
    have eq : Discv5.IPFits.ARM64.stack v = ⟨(stack s).base,96⟩ := by
      unfold Discv5.IPFits.ARM64.stack
      rw [child_stack_base setup.sp]
    rw [eq] at childStack
    exact child_stack_contains (childStack i within)

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- Each read in the bucket and nested distance trace is inside the caller's
state header, decoded ENR, or stack loan. -/
theorem bucket_child_reads_in_loans {s u t : State}
    {events : List Discv5.Bucket.ARM64.Access}
    (entry : Entry s enr) (children : CheckedChildren) (phase : RoutePhase s u enr)
    (completed : Discv5.Bucket.ARM64.Completed (bucketLinked s u) t events) :
    ∀ event ∈ events, ∀ a width, event.read = some (a,width) →
      ∀ i < width, ∃ r ∈ readRegions s, r.Contains (a+BitVec.ofNat 64 i) := by
  intro event member a width read i within
  have granted := (children.bucket.memorySafety (bucketLinked s u) t events (bucket_entry entry phase) completed).1 event member
  have inside := (granted.2.2.1 a width read).2
  rcases inside with localId | candidate | childStack
  · refine ⟨stateHeader s,by simp [readRegions],?_⟩
    have h := localId i within
    change (Discv5.EntrySet.ARM64.piece (stateHeader s) 72 32).Contains _ at h
    exact piece_contains_parent _ (entry.readValid _ (by simp [readRegions])) (by change 72+32≤2096; decide) h
  · refine ⟨enrInput s,by simp [readRegions],?_⟩
    have candidatePiece : ∀ i < width, (Discv5.EntrySet.ARM64.piece (enrInput s) 0 32).Contains (a+BitVec.ofNat 64 i) := by
      intro j bound
      have h := candidate j bound
      change (Region.mk (enrBase s) 32).Contains _ at h
      simpa [Discv5.EntrySet.ARM64.piece,enrInput] using h
    exact piece_contains_parent _ (entry.readValid _ (by simp [readRegions])) (by change 0+32≤128; decide) (candidatePiece i within)
  · refine ⟨stack s,by simp [readRegions],?_⟩
    have eq : Discv5.Bucket.ARM64.stack (bucketLinked s u) = ⟨(stack s).base,96⟩ := by
      unfold Discv5.Bucket.ARM64.stack
      rw [child_stack_base (show (bucketLinked s u).sp = privateSP s from phase.sp)]
    rw [eq] at childStack
    exact child_stack_contains (childStack i within)

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- The copy destination is the selected slot, so every byte written by an
actual copy call lies in the caller's table loan. -/
theorem copy_child_writes_in_table {s v t : State} {i off : Nat} {src : Region} {next : Site}
    {events : List Discv5.Copy.ARM64.Observation}
    (entry : Entry s enr) (children : CheckedChildren)
    (fit : i<442) (space : off+src.size≤448) (base : off<448)
    (setup : CopySetup s v i off src next)
    (completed : Discv5.Copy.ARM64.Completed v t events) :
    ∀ event ∈ events, ∀ a width, event.write = some (a,width) →
      ∀ j < width, (tableLoan s).Contains (a+BitVec.ofNat 64 j) := by
  intro event member a width write j within
  have granted := (children.copy.memorySafety v t events (copy_entry entry fit space base setup) completed).1 event member
  have inOutput := ((granted.2.2.2 a width write j within).1)
  change Discv5.Copy.ARM64.Within (v.readReg64 .x0) (v.readReg64 .x2).toNat _ at inOutput
  rw [setup.destination,setup.size] at inOutput
  apply selected_table entry fit
  apply Discv5.EntrySet.ARM64.within_piece (selectedRegion s i) (slot_region entry fit) space
  exact inOutput

/-- Mapping a copy's source loan into a caller read loan maps each actual
copy read into that same declared loan. -/
theorem copy_child_reads_in_loan {s v t : State} {i off : Nat} {src r : Region} {next : Site}
    {events : List Discv5.Copy.ARM64.Observation}
    (entry : Entry s enr) (children : CheckedChildren)
    (fit : i<442) (space : off+src.size≤448) (base : off<448)
    (setup : CopySetup s v i off src next)
    (sourceWithin : ∀ a, src.Contains a → r.Contains a)
    (completed : Discv5.Copy.ARM64.Completed v t events) :
    ∀ event ∈ events, ∀ a width, event.read = some (a,width) →
      ∀ j < width, r.Contains (a+BitVec.ofNat 64 j) := by
  intro event member a width read j within
  have granted := (children.copy.memorySafety v t events (copy_entry entry fit space base setup) completed).1 event member
  have inSource := ((granted.2.2.1 a width read j within).1)
  change Discv5.Copy.ARM64.Within (v.readReg64 .x1) (v.readReg64 .x2).toNat _ at inSource
  rw [setup.source,setup.size] at inSource
  exact sourceWithin _ (Discv5.EntrySet.ARM64.within_region src setup.input.valid inSource)

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- The actual zero call writes exclusively within the selected table slot. -/
theorem zero_child_writes_in_table {s u t : State} {bucket : Address} {i : Nat}
    {events : List Discv5.Zero.ARM64.Observation}
    (entry : Entry s enr) (children : CheckedChildren) (phase : Selected s u bucket)
    (chosen : chosenSlot s bucket = some i)
    (completed : Discv5.Zero.ARM64.Completed (zeroLinked s u i) t events) :
    ∀ event ∈ events, ∀ a width, event.write = some (a,width) →
      ∀ j < width, (tableLoan s).Contains (a+BitVec.ofNat 64 j) := by
  intro event member a width write j within
  have granted := (children.zero.memorySafety (zeroLinked s u i) t events (zero_entry entry phase chosen) completed).1 event member
  have inside := (granted.2.2 a width write j within).1
  change Discv5.Zero.ARM64.Within (slotAddress (view s) i) 448 _ at inside
  exact slot_inside entry (chosen_in_range chosen) inside

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- The four concrete copy sources are all subregions of declared read loans. -/
theorem copy_sources_in_read_loans {s : State} (entry : Entry s enr) {src : Region}
    (actual : src = Discv5.EntrySet.ARM64.piece (enrInput s) 0 32 ∨
      src = Discv5.EntrySet.ARM64.piece (enrInput s) 32 33 ∨
      src = endpointSpill s ∨ src = recordPayload s) :
    ∃ r ∈ readRegions s, ∀ a, src.Contains a → r.Contains a := by
  rcases actual with rfl | rfl | rfl | rfl
  · refine ⟨enrInput s,by simp [readRegions],?_⟩
    intro a h
    exact piece_contains_parent _ (entry.readValid _ (by simp [readRegions])) (by change 0+32≤128; decide) h
  · refine ⟨enrInput s,by simp [readRegions],?_⟩
    intro a h
    exact piece_contains_parent _ (entry.readValid _ (by simp [readRegions])) (by change 32+33≤128; decide) h
  · exact ⟨stack s,by simp [readRegions],fun _ h => endpoint_in_stack entry h⟩
  · exact ⟨recordPayload s,by simp [readRegions],fun _ h => h⟩

theorem actual_copy_child_reads_in_loans {s v t : State} {i off : Nat} {src : Region} {next : Site}
    {events : List Discv5.Copy.ARM64.Observation}
    (entry : Entry s enr) (children : CheckedChildren)
    (fit : i<442) (space : off+src.size≤448) (base : off<448)
    (setup : CopySetup s v i off src next)
    (actual : src = Discv5.EntrySet.ARM64.piece (enrInput s) 0 32 ∨
      src = Discv5.EntrySet.ARM64.piece (enrInput s) 32 33 ∨
      src = endpointSpill s ∨ src = recordPayload s)
    (completed : Discv5.Copy.ARM64.Completed v t events) :
    ∀ event ∈ events, ∀ a width, event.read = some (a,width) →
      ∀ j < width, ∃ r ∈ readRegions s, r.Contains (a+BitVec.ofNat 64 j) := by
  obtain ⟨r,member,sourceWithin⟩ := copy_sources_in_read_loans entry actual
  intro event inTrace a width read j within
  exact ⟨r,member,copy_child_reads_in_loan entry children fit space base setup sourceWithin completed event inTrace a width read j within⟩

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- The endpoint conversion reads the caller's decoded ENR loan and writes
its private endpoint spill inside the caller's stack loan. -/
theorem endpoint_child_data_loans {s t : State}
    {events : List Discv5.ENREndpoint.ARM64.Observation}
    (entry : Entry s enr) (children : CheckedChildren)
    (completed : Discv5.ENREndpoint.ARM64.Completed (endpointLinked s) t events) :
    ∀ event ∈ events,
      (∀ a width, event.read = some (a,width) → ∀ j < width,
        (enrInput s).Contains (a+BitVec.ofNat 64 j)) ∧
      (∀ a width, event.write = some (a,width) → ∀ j < width,
        (stack s).Contains (a+BitVec.ofNat 64 j)) := by
  intro event member
  have granted := (children.endpoint.memorySafety (endpointLinked s) t events (endpoint_entry entry) completed).1 event member
  constructor
  · intro a width read j within
    have inside := (granted.2.2.1 a width read).1 j within
    change (Discv5.EntrySet.ARM64.piece (enrInput s) 80 48).Contains _ at inside
    exact piece_contains_parent _ (entry.readValid _ (by simp [readRegions])) (by change 80+48≤128; decide) inside
  · intro a width write j within
    have inside := (granted.2.2.2 a width write).1 j within
    change (endpointSpill s).Contains _ at inside
    exact endpoint_in_stack entry inside

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- Both count calls read only the caller's scratch pointer and table loans. -/
theorem count_child_reads_in_loans {s v t : State} {next : Site}
    {events : List Discv5.Model.NodeCount.ARM64.Observation}
    (entry : Entry s enr) (children : CheckedChildren) (setup : CountSetup s v next)
    (completed : Discv5.Requirements.NodeCount.ARM64.Completed v t events) :
    ∀ event ∈ events, ∀ a width, event.2 = some (a,width) →
      ∀ j < width, ∃ r ∈ readRegions s, r.Contains (a+BitVec.ofNat 64 j) := by
  intro event member a width read j within
  have inReads : (a,width) ∈ events.filterMap Prod.snd := by
    exact List.mem_filterMap.mpr ⟨event,member,read⟩
  have granted := ((children.count.memorySafety v (count_entry entry setup)).2 t events completed).1 (a,width) inReads
  rcases granted.2.2 with scratchRead | tableRead
  · refine ⟨scratch s,by simp [readRegions],?_⟩
    have h := scratchRead j within
    have eq : Discv5.Requirements.NodeCount.ARM64.scratchExtent v =
        Discv5.EntrySet.ARM64.piece (scratch s) 0 16 := by
      simp [Discv5.Requirements.NodeCount.ARM64.scratchExtent,
        Discv5.Requirements.NodeCount.ARM64.scratch,setup.ctx,Discv5.EntrySet.ARM64.piece,scratch]
    rw [eq] at h
    exact piece_contains_parent _ (entry.readValid _ (by simp [readRegions])) (by change 0+16≤32; decide) h
  · refine ⟨tableLoan s,by simp [readRegions],?_⟩
    have h := tableRead j within
    have eq : Discv5.Requirements.NodeCount.ARM64.tableExtent v = tableLoan s := by
      simp [Discv5.Requirements.NodeCount.ARM64.tableExtent,count_table entry setup,
        tableLoan,Discv5.Reference.NodeCount.slots,Discv5.Reference.NodeCount.slotSize]
    rw [eq] at h
    exact h

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- The standalone local-ID comparison reads only declared state-header and
ENR-input bytes. Its checked child contract also excludes memory writes. -/
theorem equal_child_reads_in_loans {s u t : State}
    {events : List Discv5.Model.ByteEqual.ARM64.Observation}
    (entry : Entry s enr) (children : CheckedChildren) (phase : EndpointPhase s u enr)
    (completed : Discv5.Requirements.ByteEqual.ARM64.Completed (equalLinked s u) t events) :
    ∀ event ∈ events, ∀ a, event.2 = some a →
      ∃ r ∈ readRegions s, r.Contains a := by
  intro event member a read
  have inReads : a ∈ events.filterMap Prod.snd := List.mem_filterMap.mpr ⟨event,member,read⟩
  have granted := ((children.equal.memorySafety (equalLinked s u) (equal_entry entry phase)).2 t events completed).2.1 a inReads
  rcases granted.1 with localId | remoteId
  · refine ⟨stateHeader s,by simp [readRegions],?_⟩
    change (Discv5.EntrySet.ARM64.piece (stateHeader s) 72 32).Contains a at localId
    exact piece_contains_parent _ (entry.readValid _ (by simp [readRegions])) (by change 72+32≤2096; decide) localId
  · refine ⟨enrInput s,by simp [readRegions],?_⟩
    change (Region.mk (enrBase s) 32).Contains a at remoteId
    have asPiece : (Discv5.EntrySet.ARM64.piece (enrInput s) 0 32).Contains a := by
      simpa [Discv5.EntrySet.ARM64.piece,enrInput] using remoteId
    exact piece_contains_parent _ (entry.readValid _ (by simp [readRegions])) (by change 0+32≤128; decide) asPiece

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- Byte-granular declared data regions for a wrapper observation. -/
def CallerDataLoaned (s : State) (event : Event) : Prop :=
  match event with
  | .caller e =>
      (∀ a width, e.read = some (a,width) → ∀ i < width,
        ∃ r ∈ readRegions s, r.Contains (a+BitVec.ofNat 64 i)) ∧
      (∀ a width, e.write = some (a,width) → ∀ i < width,
        ∃ r ∈ writeRegions s, r.Contains (a+BitVec.ofNat 64 i))
  | .child .. => True

theorem private_stack_span {s : State} (entry : Entry s enr) {off width : Nat}
    (fit : off+width≤128) {j : Nat} (within : j<width) :
    (stack s).Contains (privateSP s+BitVec.ofNat 64 off+BitVec.ofNat 64 j) := by
  rw [local_base,BitVec.add_assoc,← BitVec.ofNat_add,BitVec.add_assoc,
    show 96#64 = BitVec.ofNat 64 96 from rfl,← BitVec.ofNat_add]
  change (stack s).Contains ((stack s).base + BitVec.ofNat 64 (96+(off+j)))
  exact Discv5.Bucket.ARM64.offset_in (stack_valid entry) (by change 96+(off+j)<224; omega)

/-- The six concrete prologue stores stay in the declared stack write loan. -/
theorem setup_events_data_loaned {s : State} (entry : Entry s enr) :
    ∀ event ∈ setupEvents s, CallerDataLoaned s event := by
  intro event member
  simp [setupEvents,saveEvents,marked] at member
  rcases member with h | h | h | h | h | h | h <;> subst event
  all_goals simp [CallerDataLoaned]
  all_goals intro j within
  all_goals refine ⟨stack s,by simp [writeRegions],?_⟩
  all_goals first
    | simpa using (private_stack_span entry (off:=0) (width:=16) (by decide) within)
    | simpa using (private_stack_span entry (off:=16) (width:=16) (by decide) within)
    | simpa using (private_stack_span entry (off:=32) (width:=16) (by decide) within)
    | simpa using (private_stack_span entry (off:=48) (width:=16) (by decide) within)
    | simpa using (private_stack_span entry (off:=64) (width:=16) (by decide) within)
    | simpa using (private_stack_span entry (off:=80) (width:=16) (by decide) within)

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- The six concrete epilogue loads stay in the declared stack read loan. -/
theorem finish_events_data_loaned {s : State} (entry : Entry s enr) :
    ∀ event ∈ finishTrace s, CallerDataLoaned s event := by
  intro event member
  simp [finishTrace,restoreTrace,restoreAccess,Discv5.Bucket.ARM64.slot,marked] at member
  rcases member with h | h | h | h | h | h | h <;> subst event
  all_goals simp [CallerDataLoaned]
  all_goals intro j within
  all_goals refine ⟨stack s,by simp [readRegions],?_⟩
  all_goals first
    | simpa using (private_stack_span entry (off:=0) (width:=16) (by decide) within)
    | simpa using (private_stack_span entry (off:=16) (width:=16) (by decide) within)
    | simpa using (private_stack_span entry (off:=32) (width:=16) (by decide) within)
    | simpa using (private_stack_span entry (off:=48) (width:=16) (by decide) within)
    | simpa using (private_stack_span entry (off:=64) (width:=16) (by decide) within)
    | simpa using (private_stack_span entry (off:=80) (width:=16) (by decide) within)

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem read_event_loaned {s : State} {pc a : Address} {width : Nat} {r : Region}
    (member : r ∈ readRegions s) (span : ∀ j<width, r.Contains (a+BitVec.ofNat 64 j)) :
    CallerDataLoaned s (.caller ⟨pc,some (a,width),none⟩) := by
  simp [CallerDataLoaned]
  intro j within
  exact ⟨r,member,span j within⟩

theorem read_region_span {s : State} (entry : Entry s enr) {r : Region}
    (member : r ∈ readRegions s) {off width : Nat} (fit : off+width≤r.size)
    {j : Nat} (within : j<width) :
    r.Contains (r.base+BitVec.ofNat 64 off+BitVec.ofNat 64 j) := by
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact Discv5.Bucket.ARM64.offset_in (entry.readValid r member) (by omega)

/-- The wrapper's local-node comparison setup reads the leased scratch word. -/
theorem equal_events_data_loaned {s : State} (entry : Entry s enr) :
    ∀ event ∈ equalEvents s, CallerDataLoaned s event := by
  intro event member
  simp [equalEvents] at member
  rcases member with h | h | h | h | h | h <;> subst event
  all_goals try solve | simp [marked,CallerDataLoaned]
  apply read_event_loaned (r:=scratch s) (by simp [readRegions])
  intro j within
  exact read_region_span entry (r:=scratch s) (by simp [readRegions]) (off:=8) (width:=8)
    (by change 8+8≤32; decide) within

/-- A known-node route reads the leased slot sequence and ENR sequence word. -/
theorem known_events_data_loaned {s : State} (entry : Entry s enr) {i : Nat} (fit : i<442) :
    ∀ event ∈ knownTrace s i, CallerDataLoaned s event := by
  intro event member
  simp [knownTrace] at member
  rcases member with h | h | h <;> subst event
  · apply read_event_loaned (r:=tableLoan s) (by simp [readRegions])
    intro j within
    rw [show (112#64) = BitVec.ofNat 64 112 from rfl,BitVec.add_assoc,← BitVec.ofNat_add]
    exact table_byte entry fit (by omega : 112+j<448)
  · apply read_event_loaned (r:=enrInput s) (by simp [readRegions])
    intro j within
    exact read_region_span entry (r:=enrInput s) (by simp [readRegions]) (off:=72) (width:=8)
      (by change 72+8≤128; decide) within
  · simp [marked,CallerDataLoaned]

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem caller_data_loaned_iff (s : State) (e : Access) :
    DataLoaned s (.caller e) ↔ CallerDataLoaned s (.caller e) := Iff.rfl

theorem endpoint_flattened_data_loaned {s t : State}
    {events : List Discv5.ENREndpoint.ARM64.Observation}
    (entry : Entry s enr) (children : CheckedChildren)
    (completed : Discv5.ENREndpoint.ARM64.Completed (endpointLinked s) t events) :
    ∀ event ∈ events.map (Event.child .endpoint), DataLoaned s event := by
  intro event member
  obtain ⟨e,within,rfl⟩ := List.mem_map.mp member
  have bounds := endpoint_child_data_loans entry children completed e within
  constructor
  · intro a width read j fit
    exact ⟨enrInput s,by simp [readRegions],bounds.1 a width read j fit⟩
  · intro a width write j fit
    exact ⟨stack s,by simp [writeRegions],bounds.2 a width write j fit⟩

theorem find_flattened_data_loaned {s u t : State}
    {events : List Discv5.NodeFind.ARM64.Access}
    (entry : Entry s enr) (children : CheckedChildren) (phase : SelfPhase s u enr)
    (completed : Discv5.NodeFind.ARM64.Completed (findLinked s u) t events) :
    ∀ event ∈ events.map (Event.child .find), DataLoaned s event := by
  intro event member
  obtain ⟨e,within,rfl⟩ := List.mem_map.mp member
  constructor
  · exact find_child_reads_in_loans entry children phase completed e within
  · intro a width write j fit
    exact ⟨stack s,by simp [writeRegions],find_child_writes_in_stack entry children phase completed e within a width write j fit⟩

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem fits_flattened_data_loaned {s v t : State} {site : Site}
    {events : List Discv5.IPFits.ARM64.Access}
    (entry : Entry s enr) (children : CheckedChildren) (setup : FitsSetup s v enr site)
    (completed : Discv5.IPFits.ARM64.Completed v t events) :
    ∀ event ∈ events.map (Event.child .fits), DataLoaned s event := by
  intro event member
  obtain ⟨e,within,rfl⟩ := List.mem_map.mp member
  constructor
  · exact fits_child_reads_in_loans entry children setup completed e within
  · intro a width write j fit
    exact ⟨stack s,by simp [writeRegions],fits_child_writes_in_stack entry children setup completed e within a width write j fit⟩

theorem bucket_flattened_data_loaned {s u t : State}
    {events : List Discv5.Bucket.ARM64.Access}
    (entry : Entry s enr) (children : CheckedChildren) (phase : RoutePhase s u enr)
    (completed : Discv5.Bucket.ARM64.Completed (bucketLinked s u) t events) :
    ∀ event ∈ events.map (Event.child .bucket), DataLoaned s event := by
  intro event member
  obtain ⟨e,within,rfl⟩ := List.mem_map.mp member
  constructor
  · exact bucket_child_reads_in_loans entry children phase completed e within
  · intro a width write j fit
    exact ⟨stack s,by simp [writeRegions],bucket_child_writes_in_stack entry children phase completed e within a width write j fit⟩

theorem count_flattened_data_loaned {s v t : State} {next : Site}
    {events : List Discv5.Model.NodeCount.ARM64.Observation}
    (entry : Entry s enr) (children : CheckedChildren) (setup : CountSetup s v next)
    (completed : Discv5.Requirements.NodeCount.ARM64.Completed v t events) :
    ∀ event ∈ events.map (Event.child .count), DataLoaned s event := by
  intro event member
  obtain ⟨e,within,rfl⟩ := List.mem_map.mp member
  constructor
  · exact count_child_reads_in_loans entry children setup completed e within
  · simp [eventWrite]

theorem zero_flattened_data_loaned {s u t : State} {bucket : Address} {i : Nat}
    {events : List Discv5.Zero.ARM64.Observation}
    (entry : Entry s enr) (children : CheckedChildren) (phase : Selected s u bucket)
    (chosen : chosenSlot s bucket = some i)
    (completed : Discv5.Zero.ARM64.Completed (zeroLinked s u i) t events) :
    ∀ event ∈ events.map (Event.child .zero), DataLoaned s event := by
  intro event member
  obtain ⟨e,within,rfl⟩ := List.mem_map.mp member
  constructor
  · simp [eventRead]
  · intro a width write j fit
    exact ⟨tableLoan s,by simp [writeRegions],zero_child_writes_in_table entry children phase chosen completed e within a width write j fit⟩

theorem copy_flattened_data_loaned {s v t : State} {i off : Nat} {src : Region} {next : Site}
    {events : List Discv5.Copy.ARM64.Observation}
    (entry : Entry s enr) (children : CheckedChildren)
    (fit : i<442) (space : off+src.size≤448) (base : off<448)
    (setup : CopySetup s v i off src next)
    (actual : src = Discv5.EntrySet.ARM64.piece (enrInput s) 0 32 ∨
      src = Discv5.EntrySet.ARM64.piece (enrInput s) 32 33 ∨
      src = endpointSpill s ∨ src = recordPayload s)
    (completed : Discv5.Copy.ARM64.Completed v t events) :
    ∀ event ∈ events.map (Event.child .copy), DataLoaned s event := by
  intro event member
  obtain ⟨e,within,rfl⟩ := List.mem_map.mp member
  constructor
  · exact actual_copy_child_reads_in_loans entry children fit space base setup actual completed e within
  · intro a width write j bound
    exact ⟨tableLoan s,by simp [writeRegions],copy_child_writes_in_table entry children fit space base setup completed e within a width write j bound⟩

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem equal_flattened_data_loaned {s u t : State}
    {events : List Discv5.Model.ByteEqual.ARM64.Observation}
    (entry : Entry s enr) (children : CheckedChildren) (phase : EndpointPhase s u enr)
    (completed : Discv5.Requirements.ByteEqual.ARM64.Completed (equalLinked s u) t events) :
    ∀ event ∈ events.map (Event.child .equal), DataLoaned s event := by
  intro event member
  obtain ⟨e,within,rfl⟩ := List.mem_map.mp member
  constructor
  · intro a width read j fit
    cases h : e.2 with
    | none => simp [eventRead,h] at read
    | some p =>
      simp [eventRead,h] at read
      obtain ⟨rfl,rfl⟩ := read
      have zero : j=0 := by omega
      subst j
      simpa using equal_child_reads_in_loans entry children phase completed e within p h
  · simp [eventWrite]

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- The actual native prefix through endpoint conversion has a flattened
trace whose every data access lies in the declared read or write loans. -/
theorem native_endpoint_prefix_data_loaned {s : State}
    (entry : Entry s enr) (children : CheckedChildren) :
    ∃ t events, Replay s.pc (continuation s) s events t ∧
      ∀ event ∈ events, DataLoaned s event := by
  obtain ⟨t,trace,done,_,_,_,_⟩ := children.endpoint.termination (endpointLinked s) (endpoint_entry entry)
  have called : Replay s.pc (continuation s) (endpointLinked s)
      (trace.map (Event.child .endpoint)) t := by
    simpa only [List.append_nil] using
      (Replay.child (base:=s.pc) (stop:=continuation s) 12 rfl rfl rfl (endpoint_entry entry) done (.done t))
  refine ⟨t,setupEvents s ++ ([7,8,9,10,11,12].map (marked s) ++ trace.map (Event.child .endpoint)),
    (prologue entry).append ((endpoint_setup entry).append called),?_⟩
  intro event member
  rcases List.mem_append.mp member with setup | later
  · cases event with
    | caller access => exact (caller_data_loaned_iff s access).2 (setup_events_data_loaned entry _ setup)
    | child kind access =>
      simp [setupEvents,saveEvents,marked] at setup
  · rcases List.mem_append.mp later with markedEvents | childEvents
    · obtain ⟨site,_,rfl⟩ := List.mem_map.mp markedEvents
      simp [DataLoaned,eventRead,eventWrite,marked]
    · exact endpoint_flattened_data_loaned entry children done event childEvents

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem setup_flattened_data_loaned {s : State} (entry : Entry s enr) :
    ∀ event ∈ setupEvents s, DataLoaned s event := by
  intro event member
  cases event with
  | caller access => exact (caller_data_loaned_iff s access).2 (setup_events_data_loaned entry _ member)
  | child kind access => simp [setupEvents,saveEvents,marked] at member

theorem finish_flattened_data_loaned {s : State} (entry : Entry s enr) :
    ∀ event ∈ finishTrace s, DataLoaned s event := by
  intro event member
  cases event with
  | caller access => exact (caller_data_loaned_iff s access).2 (finish_events_data_loaned entry _ member)
  | child kind access => simp [finishTrace,restoreTrace,restoreAccess,marked] at member

/-- On the missing-endpoint route the complete actual first-return trace,
including endpoint-child retirements, stays within the declared loans. -/
theorem missing_endpoint_complete_data_loaned {s : State}
    (entry : Entry s enr) (children : CheckedChildren)
    (missing : ∃ ep, udpProjection enr = .ok (0#64,ep)) :
    ∃ t events, Completed s t events ∧ ∀ event ∈ events, DataLoaned s event := by
  obtain ⟨v,trace,first,phase,_,childDone⟩ := convert_endpoint_bounded_recorded entry children
  obtain ⟨ep,unknown⟩ := missing
  have result : v.readReg64 .x0 = 0#64 :=
    congrArg Prod.fst (Except.ok.inj (phase.typed.symm.trans unknown))
  let w := v.setPC (sitePC s.pc 104)
  have step : (program s.pc).evalInst instructions[13]! v = w := by
    change (if v.readReg64 .x0 == 0#64 then v.setPC (v.pc+364#64) else v.advancePC) = _
    rw [if_pos (beq_iff_eq.mpr result),phase.cursor.pc,site_edge _ 13 104 364#64 (by decide)]
  have branch : Replay s.pc (continuation s) v [marked s 13] w := by
    have replay := retire_inside entry 13 phase.cursor.image phase.cursor.running phase.cursor.pc step
    change Replay s.pc (continuation s) v [.caller ⟨v.pc,none,none⟩] w at replay
    rwa [phase.cursor.pc] at replay
  have cursor : AfterCursor s 104 w := ⟨rfl,phase.cursor.running,phase.saved,phase.sp⟩
  obtain ⟨t,tail,pc,sp,live,memory,code,abi,thread,symbols⟩ := finish entry cursor
  refine ⟨t,setupEvents s ++ (([7,8,9,10,11,12].map (marked s) ++ trace.map (Event.child .endpoint)) ++
        ([marked s 13] ++ finishTrace s)),
    ⟨(prologue entry).append (first.append (branch.append tail)),pc,live⟩,?_⟩
  intro event member
  rcases List.mem_append.mp member with h | h
  · exact setup_flattened_data_loaned entry event h
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨site,_,rfl⟩ := List.mem_map.mp h
        simp [DataLoaned,eventRead,eventWrite,marked]
      · exact endpoint_flattened_data_loaned entry children childDone event h
    · rcases List.mem_append.mp h with h | h
      · simp at h
        subst event
        simp [DataLoaned,eventRead,eventWrite,marked]
      · exact finish_flattened_data_loaned entry event h

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- Every allowed replay prefix on the missing-endpoint path inherits the
loan guarantees of that path's unique complete native execution. -/
theorem missing_endpoint_prefix_data_loaned {s u : State} {events : List Event}
    (entry : Entry s enr) (children : CheckedChildren)
    (missing : ∃ ep, udpProjection enr = .ok (0#64,ep))
    (headRun : Replay s.pc (continuation s) s events u) :
    ∀ event ∈ events, DataLoaned s event := by
  obtain ⟨t,whole,complete,loaned⟩ := missing_endpoint_complete_data_loaned entry children missing
  obtain ⟨tail,eq,_⟩ := complete.1.prefix entry children complete.2.1 headRun
  intro event member
  apply loaned event
  rw [eq]
  exact List.mem_append.mpr (.inl member)

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem equal_events_flattened_data_loaned {s : State} (entry : Entry s enr) :
    ∀ event ∈ equalEvents s, DataLoaned s event := by
  intro event member
  cases event with
  | caller access => exact (caller_data_loaned_iff s access).2 (equal_events_data_loaned entry _ member)
  | child kind access => simp [equalEvents,marked] at member

/-- The local-node rejection route has a fully loaned first-return trace,
including its endpoint and standalone equality child executions. -/
theorem local_node_complete_data_loaned {s : State}
    (entry : Entry s enr) (children : CheckedChildren)
    (available : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 ≠ 0#64)
    (localNode : (view s).localId = (decodedRecord s enr).id) :
    ∃ t events, Completed s t events ∧ ∀ event ∈ events, DataLoaned s event := by
  obtain ⟨a,epTrace,convert,ep,_,epDone⟩ := convert_endpoint_bounded_recorded entry children
  obtain ⟨ip4,ip6,udp4,udp6,layout⟩ := entry.endpointFields
  have projected := udp_projection_eq layout
  have value : a.readReg64 .x0 = (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 :=
    congrArg Prod.fst (Except.ok.inj (ep.typed.symm.trans projected))
  have nonzero : a.readReg64 .x0 ≠ 0#64 := value.symm ▸ available
  obtain ⟨b,eqTrace,comparison,self,_,eqDone⟩ := compare_local_bounded_recorded entry children ep nonzero
  have localId : (view s).localId = Discv5.LogDistance.ARM64.readNodeId s.mem (enrBase s) := localNode
  have hit : b.readReg64 .x0 ≠ 0#64 := by
    rw [self.result,self.identityStable,if_pos localId]
    decide
  obtain ⟨checking,cursor⟩ := self_test entry self
  rw [if_neg hit] at cursor
  have saved : AfterCursor s 104 (afterSelfTest s b) := ⟨cursor.pc,cursor.running,self.saved,self.sp⟩
  obtain ⟨t,tail,pc,sp,live,memory,code,abi,thread,symbols⟩ := finish entry saved
  refine ⟨t,setupEvents s ++ (([7,8,9,10,11,12].map (marked s) ++ epTrace.map (Event.child .endpoint)) ++
    ((equalEvents s ++ eqTrace.map (Event.child .equal)) ++
      (([19,20,21].map (marked s)) ++ finishTrace s))),
    ⟨(prologue entry).append (convert.append (comparison.append (checking.append tail))),pc,live⟩,?_⟩
  intro event member
  rcases List.mem_append.mp member with h | h
  · exact setup_flattened_data_loaned entry event h
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨site,_,rfl⟩ := List.mem_map.mp h
        simp [DataLoaned,eventRead,eventWrite,marked]
      · exact endpoint_flattened_data_loaned entry children epDone event h
    · rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · exact equal_events_flattened_data_loaned entry event h
        · exact equal_flattened_data_loaned entry children ep eqDone event h
      · rcases List.mem_append.mp h with h | h
        · obtain ⟨site,_,rfl⟩ := List.mem_map.mp h
          simp [DataLoaned,eventRead,eventWrite,marked]
        · exact finish_flattened_data_loaned entry event h

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem marked_events_data_loaned (s : State) (sites : List Site) :
    ∀ event ∈ sites.map (marked s), DataLoaned s event := by
  intro event member
  obtain ⟨site,_,rfl⟩ := List.mem_map.mp member
  simp [DataLoaned,eventRead,eventWrite,marked]

theorem known_events_flattened_data_loaned {s : State} (entry : Entry s enr) {i : Nat} (fit : i<442) :
    ∀ event ∈ knownTrace s i, DataLoaned s event := by
  intro event member
  cases event with
  | caller access => exact (caller_data_loaned_iff s access).2 (known_events_data_loaned entry fit _ member)
  | child kind access => simp [knownTrace,marked] at member

theorem route_events_data_loaned {s u : State} {events : List Event}
    (entry : Entry s enr) (children : CheckedChildren) (phase : SelfPhase s u enr)
    (recorded : ∃ middle childEvents, events =
      (([19,20,21,22,23,24].map (marked s)) ++ childEvents.map (Event.child .find)) ++
        ([25,26].map (marked s)) ∧
      Discv5.NodeFind.ARM64.Completed (findLinked s u) middle childEvents) :
    ∀ event ∈ events, DataLoaned s event := by
  obtain ⟨middle,childEvents,rfl,done⟩ := recorded
  intro event member
  rcases List.mem_append.mp member with h | h
  · rcases List.mem_append.mp h with h | h
    · exact marked_events_data_loaned s _ event h
    · exact find_flattened_data_loaned entry children phase done event h
  · exact marked_events_data_loaned s _ event h

/-- The stale-known-node route has a fully loaned first-return trace. -/
theorem stale_node_complete_data_loaned {s : State} {i : Nat}
    (entry : Entry s enr) (children : CheckedChildren)
    (available : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 ≠ 0#64)
    (foreign : (view s).localId ≠ (decodedRecord s enr).id)
    (known : findIndex s enr = some i)
    (stale : enr.seq.toNat ≤ ((view s).slots i).sequence.toNat) :
    ∃ t events, Completed s t events ∧ ∀ event ∈ events, DataLoaned s event := by
  obtain ⟨a,epTrace,convert,ep,_,epDone⟩ := convert_endpoint_bounded_recorded entry children
  obtain ⟨ip4,ip6,udp4,udp6,layout⟩ := entry.endpointFields
  have projected := udp_projection_eq layout
  have value : a.readReg64 .x0 = (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 :=
    congrArg Prod.fst (Except.ok.inj (ep.typed.symm.trans projected))
  have nonzero : a.readReg64 .x0 ≠ 0#64 := value.symm ▸ available
  obtain ⟨b,eqTrace,comparison,self,_,eqDone⟩ := compare_local_bounded_recorded entry children ep nonzero
  have foreign' : (view s).localId ≠ Discv5.LogDistance.ARM64.readNodeId s.mem (enrBase s) := foreign
  obtain ⟨c,routeEvents,routing,phase,routeRecorded,_⟩ := route_bounded_recorded entry children self foreign'
  obtain ⟨compared,at30⟩ := known_cmp entry phase known
  have width : (incomingSequence enr).toNat = enr.seq.toNat := by
    unfold incomingSequence
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
    exact enr.seq.toBitVec.isLt
  have test : ConditionHolds .LS (knownCmp s c enr i).pstate = true := by
    change ConditionHolds .LS (Discv5.Model.Closer.ARM64.compareFlags
      (incomingSequence enr) ((view s).slots i).sequence) = true
    rw [cmp_ls,width,decide_eq_true stale]
  obtain ⟨branch,at104⟩ := at30.conditional (j:=104) entry .LS 296#64 true rfl test (by decide)
  let v := (knownCmp s c enr i).setPC (sitePC s.pc 104)
  have saved : AfterCursor s 104 v := ⟨at104.pc,at104.running,phase.saved,phase.sp⟩
  obtain ⟨t,tail,pc,sp,live,memory,code,abi,thread,symbols⟩ := finish entry saved
  refine ⟨t,setupEvents s ++ (([7,8,9,10,11,12].map (marked s) ++ epTrace.map (Event.child .endpoint)) ++
       ((equalEvents s ++ eqTrace.map (Event.child .equal)) ++
        (routeEvents ++ (knownTrace s i ++ ([marked s 30] ++ finishTrace s))))),
    ⟨(prologue entry).append (convert.append (comparison.append (routing.append
      (compared.append (branch.append tail))))),pc,live⟩,?_⟩
  intro event member
  rcases List.mem_append.mp member with h | h
  · exact setup_flattened_data_loaned entry event h
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact marked_events_data_loaned s _ event h
      · exact endpoint_flattened_data_loaned entry children epDone event h
    · rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · exact equal_events_flattened_data_loaned entry event h
        · exact equal_flattened_data_loaned entry children ep eqDone event h
      · rcases List.mem_append.mp h with h | h
        · exact route_events_data_loaned entry children self routeRecorded event h
        · rcases List.mem_append.mp h with h | h
          · exact known_events_flattened_data_loaned entry (find_in_range known) event h
          · rcases List.mem_append.mp h with h | h
            · simp at h
              subst event
              simp [DataLoaned,eventRead,eventWrite,marked]
            · exact finish_flattened_data_loaned entry event h

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem known_fits_events_data_loaned {s : State} (entry : Entry s enr) {i : Nat} (fit : i<442) :
    ∀ event ∈ knownFitsEvents s i, DataLoaned s event := by
  intro event member
  unfold knownFitsEvents at member
  rcases List.mem_append.mp member with h | h
  · exact known_events_flattened_data_loaned entry fit event h
  · simp at h
    rcases h with h | h | h | h | h | h <;> subst event
    all_goals try solve | simp [DataLoaned,eventRead,eventWrite,marked]
    apply (caller_data_loaned_iff s _).2
    apply read_event_loaned (r:=tableLoan s) (by simp [readRegions])
    intro j within
    rw [show (105#64) = BitVec.ofNat 64 105 from rfl,BitVec.add_assoc,← BitVec.ofNat_add]
    exact table_byte entry fit (by omega : 105+j<448)

theorem known_fit_route_events_data_loaned {s u : State} {i : Nat} {events : List Event}
    (entry : Entry s enr) (children : CheckedChildren) (phase : RoutePhase s u enr)
    (known : findIndex s enr = some i) (fresh : ((view s).slots i).sequence.toNat < enr.seq.toNat)
    (recorded : ∃ middle childEvents tail, events = knownFitsEvents s i ++ (childEvents.map (Event.child .fits) ++ tail) ∧
      Discv5.IPFits.ARM64.Completed (knownFitsLinked s u enr i) middle childEvents ∧
      (tail = [marked s 36,marked s 37,marked s 38] ∨ tail = [marked s 36,marked s 37,marked s 38,marked s 39])) :
    ∀ event ∈ events, DataLoaned s event := by
  obtain ⟨middle,childEvents,tail,rfl,done,tailEvents⟩ := recorded
  have fit : i<442 := find_in_range known
  have setup := (known_fits_setup entry phase known fresh).2
  intro event member
  rcases List.mem_append.mp member with h | h
  · exact known_fits_events_data_loaned entry fit event h
  · rcases List.mem_append.mp h with h | h
    · exact fits_flattened_data_loaned entry children setup done event h
    · rcases tailEvents with rfl | rfl
      · exact marked_events_data_loaned s [36,37,38] event (by simpa using h)
      · exact marked_events_data_loaned s [36,37,38,39] event (by simpa using h)

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- A denied update to a known node has a fully loaned first-return trace. -/
theorem known_denied_complete_data_loaned {s : State} {i : Nat}
    (entry : Entry s enr) (children : CheckedChildren)
    (available : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 ≠ 0#64)
    (foreign : (view s).localId ≠ (decodedRecord s enr).id)
    (known : findIndex s enr = some i)
    (fresh : ((view s).slots i).sequence.toNat < enr.seq.toNat)
    (denied : knownPermitted s i = false) :
    ∃ t events, Completed s t events ∧ ∀ event ∈ events, DataLoaned s event := by
  obtain ⟨a,epTrace,convert,ep,_,epDone⟩ := convert_endpoint_bounded_recorded entry children
  obtain ⟨ip4,ip6,udp4,udp6,layout⟩ := entry.endpointFields
  have projected := udp_projection_eq layout
  have value : a.readReg64 .x0 = (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 :=
    congrArg Prod.fst (Except.ok.inj (ep.typed.symm.trans projected))
  have nonzero : a.readReg64 .x0 ≠ 0#64 := value.symm ▸ available
  obtain ⟨b,eqTrace,comparison,self,_,eqDone⟩ := compare_local_bounded_recorded entry children ep nonzero
  have foreign' : (view s).localId ≠ Discv5.LogDistance.ARM64.readNodeId s.mem (enrBase s) := foreign
  obtain ⟨c,routeEvents,routing,phase,routeRecorded,_⟩ := route_bounded_recorded entry children self foreign'
  obtain ⟨v,fitEvents,fitTrace,fitPhase,fitRecorded,_⟩ :=
    known_fit_route_bounded_recorded entry children phase known fresh
  have atReturn := fitPhase.cursor
  change Cursor s (if knownPermitted s i then 83 else 104) v at atReturn
  simp only [denied,Bool.false_eq_true,if_false] at atReturn
  have saved : AfterCursor s 104 v := ⟨atReturn.pc,atReturn.running,fitPhase.saved,fitPhase.sp⟩
  obtain ⟨t,tail,pc,sp,live,memory,code,abi,thread,symbols⟩ := finish entry saved
  refine ⟨t,setupEvents s ++ (([7,8,9,10,11,12].map (marked s) ++ epTrace.map (Event.child .endpoint)) ++
       ((equalEvents s ++ eqTrace.map (Event.child .equal)) ++ (routeEvents ++ (fitEvents ++ finishTrace s)))),
    ⟨(prologue entry).append (convert.append (comparison.append (routing.append (fitTrace.append tail)))),pc,live⟩,?_⟩
  intro event member
  rcases List.mem_append.mp member with h | h
  · exact setup_flattened_data_loaned entry event h
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact marked_events_data_loaned s _ event h
      · exact endpoint_flattened_data_loaned entry children epDone event h
    · rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · exact equal_events_flattened_data_loaned entry event h
        · exact equal_flattened_data_loaned entry children ep eqDone event h
      · rcases List.mem_append.mp h with h | h
        · exact route_events_data_loaned entry children self routeRecorded event h
        · rcases List.mem_append.mp h with h | h
          · exact known_fit_route_events_data_loaned entry children phase known fresh fitRecorded event h
          · exact finish_flattened_data_loaned entry event h

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- Any replay prefix inherits byte-level grants from a fully loaned first
return, independently of the selected routing case. -/
theorem complete_data_loan_implies_prefix {s u : State} {events : List Event}
    (entry : Entry s enr) (children : CheckedChildren)
    (existsComplete : ∃ t allEvents, Completed s t allEvents ∧
      ∀ event ∈ allEvents, DataLoaned s event)
    (headRun : Replay s.pc (continuation s) s events u) :
    ∀ event ∈ events, DataLoaned s event := by
  obtain ⟨t,whole,complete,loaned⟩ := existsComplete
  obtain ⟨tail,eq,_⟩ := complete.1.prefix entry children complete.2.1 headRun
  intro event member
  apply loaned event
  rw [eq]
  exact List.mem_append.mpr (.inl member)

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem new_fit_route_events_data_loaned {s u : State} {events : List Event}
    (entry : Entry s enr) (children : CheckedChildren) (phase : RoutePhase s u enr)
    (recorded : ∃ middle bucketEvents fitMiddle fitEvents,
      events = (([.caller ⟨sitePC s.pc 40,some (scratchBase s+8#64,8),none⟩,marked s 41,marked s 42] ++
        bucketEvents.map (Event.child .bucket)) ++ [43,44,45,46,47,48].map (marked s)) ++
        (fitEvents.map (Event.child .fits) ++ [marked s 49]) ∧
      Discv5.Bucket.ARM64.Completed (bucketLinked s u) middle bucketEvents ∧
      FitsSetup s (newFitsLinked s middle enr) enr 49 ∧
      Discv5.IPFits.ARM64.Completed (newFitsLinked s middle enr) fitMiddle fitEvents) :
    ∀ event ∈ events, DataLoaned s event := by
  obtain ⟨middle,bucketEvents,fitMiddle,fitEvents,rfl,bucketDone,setup,fitDone⟩ := recorded
  intro event member
  rcases List.mem_append.mp member with h | h
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · simp at h
        rcases h with h | h | h <;> subst event
        all_goals try solve | simp [DataLoaned,eventRead,eventWrite,marked]
        apply (caller_data_loaned_iff s _).2
        apply read_event_loaned (r:=scratch s) (by simp [readRegions])
        intro j within
        exact read_region_span entry (r:=scratch s) (by simp [readRegions]) (off:=8) (width:=8)
          (by change 8+8≤32; decide) within
      · exact bucket_flattened_data_loaned entry children phase bucketDone event h
    · exact marked_events_data_loaned s _ event h
  · rcases List.mem_append.mp h with h | h
    · exact fits_flattened_data_loaned entry children setup fitDone event h
    · simp at h
      subst event
      simp [DataLoaned,eventRead,eventWrite,marked]

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- A new-node admission denial has a fully loaned first-return trace. -/
theorem new_denied_complete_data_loaned {s : State}
    (entry : Entry s enr) (children : CheckedChildren)
    (available : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 ≠ 0#64)
    (foreign : (view s).localId ≠ (decodedRecord s enr).id)
    (new : findIndex s enr = none)
    (denied : fits (view s) (expectedEndpoint s) (selectedBucket s enr) 0 = false) :
    ∃ t events, Completed s t events ∧ ∀ event ∈ events, DataLoaned s event := by
  obtain ⟨a,epTrace,convert,ep,_,epDone⟩ := convert_endpoint_bounded_recorded entry children
  obtain ⟨ip4,ip6,udp4,udp6,layout⟩ := entry.endpointFields
  have projected := udp_projection_eq layout
  have value : a.readReg64 .x0 = (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 :=
    congrArg Prod.fst (Except.ok.inj (ep.typed.symm.trans projected))
  have nonzero : a.readReg64 .x0 ≠ 0#64 := value.symm ▸ available
  obtain ⟨b,eqTrace,comparison,self,_,eqDone⟩ := compare_local_bounded_recorded entry children ep nonzero
  have foreign' : (view s).localId ≠ Discv5.LogDistance.ARM64.readNodeId s.mem (enrBase s) := foreign
  obtain ⟨c,routeEvents,routing,phase,routeRecorded,_⟩ := route_bounded_recorded entry children self foreign'
  obtain ⟨v,fitEvents,fitTrace,fitPhase,fitRecorded,_⟩ :=
    new_fit_route_bounded_recorded entry children phase new
  have atReturn := fitPhase.cursor
  simp only [denied,Bool.false_eq_true,if_false] at atReturn
  have saved : AfterCursor s 104 v := ⟨atReturn.pc,atReturn.running,fitPhase.saved,fitPhase.sp⟩
  obtain ⟨t,tail,pc,sp,live,memory,code,abi,thread,symbols⟩ := finish entry saved
  refine ⟨t,setupEvents s ++ (([7,8,9,10,11,12].map (marked s) ++ epTrace.map (Event.child .endpoint)) ++
       ((equalEvents s ++ eqTrace.map (Event.child .equal)) ++ (routeEvents ++ (fitEvents ++ finishTrace s)))),
    ⟨(prologue entry).append (convert.append (comparison.append (routing.append (fitTrace.append tail)))),pc,live⟩,?_⟩
  intro event member
  rcases List.mem_append.mp member with h | h
  · exact setup_flattened_data_loaned entry event h
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact marked_events_data_loaned s _ event h
      · exact endpoint_flattened_data_loaned entry children epDone event h
    · rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · exact equal_events_flattened_data_loaned entry event h
        · exact equal_flattened_data_loaned entry children ep eqDone event h
      · rcases List.mem_append.mp h with h | h
        · exact route_events_data_loaned entry children self routeRecorded event h
        · rcases List.mem_append.mp h with h | h
          · exact new_fit_route_events_data_loaned entry children phase fitRecorded event h
          · exact finish_flattened_data_loaned entry event h

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem selection_events_data_loaned {s : State} (entry : Entry s enr) (children : CheckedChildren)
    {events : List Event} (selection : SelectionEvents s events) :
    ∀ event ∈ events, DataLoaned s event := by
  induction selection with
  | marked sites => exact marked_events_data_loaned s sites
  | count setup done => exact count_flattened_data_loaned entry children setup done
  | append _ _ left right =>
    intro event member
    rcases List.mem_append.mp member with h | h
    · exact left event h
    · exact right event h

/-- When no slot is available, the complete native trace including both
possible count calls stays within the declared data loans. -/
theorem no_slot_complete_data_loaned {s : State}
    (entry : Entry s enr) (children : CheckedChildren)
    (available : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 ≠ 0#64)
    (foreign : (view s).localId ≠ (decodedRecord s enr).id)
    (new : findIndex s enr = none)
    (allowed : fits (view s) (expectedEndpoint s) (selectedBucket s enr) 0 = true)
    (absent : chosenSlot s (selectedBucket s enr) = none) :
    ∃ t events, Completed s t events ∧ ∀ event ∈ events, DataLoaned s event := by
  obtain ⟨a,epTrace,convert,ep,_,epDone⟩ := convert_endpoint_bounded_recorded entry children
  obtain ⟨ip4,ip6,udp4,udp6,layout⟩ := entry.endpointFields
  have projected := udp_projection_eq layout
  have value : a.readReg64 .x0 = (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 :=
    congrArg Prod.fst (Except.ok.inj (ep.typed.symm.trans projected))
  have nonzero : a.readReg64 .x0 ≠ 0#64 := value.symm ▸ available
  obtain ⟨b,eqTrace,comparison,self,_,eqDone⟩ := compare_local_bounded_recorded entry children ep nonzero
  have foreign' : (view s).localId ≠ Discv5.LogDistance.ARM64.readNodeId s.mem (enrBase s) := foreign
  obtain ⟨c,routeEvents,routing,phase,routeRecorded,_⟩ := route_bounded_recorded entry children self foreign'
  obtain ⟨v,fitEvents,fitTrace,fitPhase,fitRecorded,_⟩ := new_fit_route_bounded_recorded entry children phase new
  obtain ⟨w,selectionEvents,selection,selected,selectionRecorded,_⟩ := selected_slot_bounded_recorded entry children fitPhase allowed
  obtain ⟨test,atReturn⟩ := select_test entry selected
  rw [if_pos absent] at test atReturn
  let ready := (Discv5.Model.NodeCount.ARM64.writeAt w 0 0#64 (sitePC s.pc 69)).setPC (sitePC s.pc 104)
  have saved : AfterCursor s 104 ready := ⟨atReturn.pc,atReturn.running,selected.saved,selected.sp⟩
  obtain ⟨t,tail,pc,sp,live,memory,code,abi,thread,symbols⟩ := finish entry saved
  refine ⟨t,setupEvents s ++ (([7,8,9,10,11,12].map (marked s) ++ epTrace.map (Event.child .endpoint)) ++
       ((equalEvents s ++ eqTrace.map (Event.child .equal)) ++
        (routeEvents ++ (fitEvents ++ (selectionEvents ++ (([68,69].map (marked s)) ++ finishTrace s)))))),
    ⟨(prologue entry).append (convert.append (comparison.append (routing.append
      (fitTrace.append (selection.append (test.append tail)))))),pc,live⟩,?_⟩
  intro event member
  rcases List.mem_append.mp member with h | h
  · exact setup_flattened_data_loaned entry event h
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact marked_events_data_loaned s _ event h
      · exact endpoint_flattened_data_loaned entry children epDone event h
    · rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · exact equal_events_flattened_data_loaned entry event h
        · exact equal_flattened_data_loaned entry children ep eqDone event h
      · rcases List.mem_append.mp h with h | h
        · exact route_events_data_loaned entry children self routeRecorded event h
        · rcases List.mem_append.mp h with h | h
          · exact new_fit_route_events_data_loaned entry children phase fitRecorded event h
          · rcases List.mem_append.mp h with h | h
            · exact selection_events_data_loaned entry children selectionRecorded event h
            · rcases List.mem_append.mp h with h | h
              · exact marked_events_data_loaned s _ event h
              · exact finish_flattened_data_loaned entry event h

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem write_event_loaned {s : State} {pc a : Address} {width : Nat} {r : Region}
    (member : r ∈ writeRegions s) (span : ∀ j<width, r.Contains (a+BitVec.ofNat 64 j)) :
    DataLoaned s (.caller ⟨pc,none,some (a,width)⟩) := by
  simp [DataLoaned,eventRead,eventWrite]
  intro j within
  exact ⟨r,member,span j within⟩

theorem commit_events_data_loaned {s : State} (entry : Entry s enr) (children : CheckedChildren)
    {events : List Event} (commit : CommitEvents s events) :
    ∀ event ∈ events, DataLoaned s event := by
  induction commit with
  | marked sites => exact marked_events_data_loaned s sites
  | copy fit space base setup actual done => exact copy_flattened_data_loaned entry children fit space base setup actual done
  | readEnr site off fit =>
    intro event member
    simp at member
    subst event
    apply (caller_data_loaned_iff s _).2
    apply read_event_loaned (r:=enrInput s) (by simp [readRegions])
    intro j within
    exact read_region_span entry (r:=enrInput s) (by simp [readRegions]) fit within
  | readRecord site off fit =>
    intro event member
    simp at member
    subst event
    apply (caller_data_loaned_iff s _).2
    apply read_event_loaned (r:=recordHeader s) (by simp [readRegions])
    intro j within
    exact read_region_span entry (r:=recordHeader s) (by simp [readRegions]) fit within
  | writeSlot site i off fit space =>
    intro event member
    simp at member
    subst event
    apply write_event_loaned (r:=tableLoan s) (by simp [writeRegions])
    intro j within
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact table_byte entry fit (by omega : off+j<448)
  | zero phase chosen done => exact zero_flattened_data_loaned entry children phase chosen done
  | readScratch site off fit =>
    intro event member
    simp at member
    subst event
    apply (caller_data_loaned_iff s _).2
    apply read_event_loaned (r:=scratch s) (by simp [readRegions])
    intro j within
    exact read_region_span entry (r:=scratch s) (by simp [readRegions]) fit within
  | readState site off fit =>
    intro event member
    simp at member
    subst event
    apply (caller_data_loaned_iff s _).2
    apply read_event_loaned (r:=stateHeader s) (by simp [readRegions])
    intro j within
    exact read_region_span entry (r:=stateHeader s) (by simp [readRegions]) fit within
  | writeRefresh site =>
    intro event member
    simp at member
    subst event
    apply write_event_loaned (r:=refreshLoan s) (by simp [writeRegions])
    intro j within
    exact Discv5.Bucket.ARM64.offset_in (entry.writeValid (refreshLoan s) (by simp [writeRegions])) within
  | writeSlotByte site i off fit space =>
    intro event member
    simp at member
    subst event
    apply write_event_loaned (r:=tableLoan s) (by simp [writeRegions])
    intro j within
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact table_byte entry fit (by omega : off+j<448)
  | finish => exact finish_flattened_data_loaned entry
  | append _ _ left right =>
    intro event member
    rcases List.mem_append.mp member with h | h
    · exact left event h
    · exact right event h

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- A permitted known-node refresh has a fully loaned first-return trace,
including all four concrete copy calls and the record metadata stores. -/
theorem known_refresh_complete_data_loaned {s : State} {i : Nat}
    (entry : Entry s enr) (children : CheckedChildren)
    (available : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 ≠ 0#64)
    (foreign : (view s).localId ≠ (decodedRecord s enr).id)
    (known : findIndex s enr = some i)
    (fresh : ((view s).slots i).sequence.toNat < enr.seq.toNat)
    (allowed : knownPermitted s i = true) :
    ∃ t events, Completed s t events ∧ ∀ event ∈ events, DataLoaned s event := by
  obtain ⟨a,epTrace,convert,ep,_,epDone⟩ := convert_endpoint_bounded_recorded entry children
  obtain ⟨ip4,ip6,udp4,udp6,layout⟩ := entry.endpointFields
  have projected := udp_projection_eq layout
  have value : a.readReg64 .x0 = (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 :=
    congrArg Prod.fst (Except.ok.inj (ep.typed.symm.trans projected))
  have nonzero : a.readReg64 .x0 ≠ 0#64 := value.symm ▸ available
  obtain ⟨b,eqTrace,comparison,self,_,eqDone⟩ := compare_local_bounded_recorded entry children ep nonzero
  have foreign' : (view s).localId ≠ Discv5.LogDistance.ARM64.readNodeId s.mem (enrBase s) := foreign
  obtain ⟨c,routeEvents,routing,phase,routeRecorded,_⟩ := route_bounded_recorded entry children self foreign'
  obtain ⟨v,fitEvents,fitTrace,fitPhase,fitRecorded,_⟩ :=
    known_fit_route_bounded_recorded entry children phase known fresh
  have fit : i<442 := find_in_range (table:=(view s)) (record:=decodedRecord s enr) known
  obtain ⟨t,commitEvents,commit,pc,live,value,memory,frame,sp,abi,w,head,tail,split,first,last,setup,commitRecorded,_⟩ :=
    commit_record_prepared_bounded_recorded entry children fit (known_commit fitPhase allowed)
  refine ⟨t,setupEvents s ++ (([7,8,9,10,11,12].map (marked s) ++ epTrace.map (Event.child .endpoint)) ++
       ((equalEvents s ++ eqTrace.map (Event.child .equal)) ++ (routeEvents ++ (fitEvents ++ commitEvents)))),
    ⟨(prologue entry).append (convert.append (comparison.append (routing.append (fitTrace.append commit)))),pc,live⟩,?_⟩
  intro event member
  rcases List.mem_append.mp member with h | h
  · exact setup_flattened_data_loaned entry event h
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact marked_events_data_loaned s _ event h
      · exact endpoint_flattened_data_loaned entry children epDone event h
    · rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · exact equal_events_flattened_data_loaned entry event h
        · exact equal_flattened_data_loaned entry children ep eqDone event h
      · rcases List.mem_append.mp h with h | h
        · exact route_events_data_loaned entry children self routeRecorded event h
        · rcases List.mem_append.mp h with h | h
          · exact known_fit_route_events_data_loaned entry children phase known fresh fitRecorded event h
          · exact commit_events_data_loaned entry children commitRecorded event h

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem new_install_complete_data_loaned {s : State} {i : Nat}
    (entry : Entry s enr) (children : CheckedChildren)
    (available : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 ≠ 0#64)
    (foreign : (view s).localId ≠ (decodedRecord s enr).id)
    (new : findIndex s enr = none)
    (allowed : fits (view s) (expectedEndpoint s) (selectedBucket s enr) 0 = true)
    (chosen : chosenSlot s (selectedBucket s enr) = some i) :
    ∃ t events, Completed s t events ∧ ∀ event ∈ events, DataLoaned s event := by
  obtain ⟨a,epTrace,convert,ep,_,epDone⟩ := convert_endpoint_bounded_recorded entry children
  obtain ⟨ip4,ip6,udp4,udp6,layout⟩ := entry.endpointFields
  have projected := udp_projection_eq layout
  have value : a.readReg64 .x0 = (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 :=
    congrArg Prod.fst (Except.ok.inj (ep.typed.symm.trans projected))
  have nonzero : a.readReg64 .x0 ≠ 0#64 := value.symm ▸ available
  obtain ⟨b,eqTrace,comparison,self,_,eqDone⟩ := compare_local_bounded_recorded entry children ep nonzero
  have foreign' : (view s).localId ≠ Discv5.LogDistance.ARM64.readNodeId s.mem (enrBase s) := foreign
  obtain ⟨c,routeEvents,routing,phase,routeRecorded,_⟩ := route_bounded_recorded entry children self foreign'
  obtain ⟨v,fitEvents,fitTrace,fitPhase,fitRecorded,_⟩ := new_fit_route_bounded_recorded entry children phase new
  obtain ⟨w,selectionEvents,selection,selected,selectionRecorded,_⟩ := selected_slot_bounded_recorded entry children fitPhase allowed
  obtain ⟨x,installEvents,install,ready,installMemory,installRecorded,_⟩ :=
    install_ready_bounded_recorded entry children selected chosen
  have fit : i<442 := chosen_in_range chosen
  obtain ⟨t,commitEvents,commit,pc,live,value,memory,frame,sp,abi,z,head,tail,split,first,last,setup,commitRecorded,_⟩ :=
    commit_record_prepared_bounded_recorded entry children fit ready
  refine ⟨t,setupEvents s ++ (([7,8,9,10,11,12].map (marked s) ++ epTrace.map (Event.child .endpoint)) ++
       ((equalEvents s ++ eqTrace.map (Event.child .equal)) ++
        (routeEvents ++ (fitEvents ++ (selectionEvents ++ (installEvents ++ commitEvents)))))),
    ⟨(prologue entry).append (convert.append (comparison.append (routing.append
      (fitTrace.append (selection.append (install.append commit)))))),pc,live⟩,?_⟩
  intro event member
  rcases List.mem_append.mp member with h | h
  · exact setup_flattened_data_loaned entry event h
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact marked_events_data_loaned s _ event h
      · exact endpoint_flattened_data_loaned entry children epDone event h
    · rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · exact equal_events_flattened_data_loaned entry event h
        · exact equal_flattened_data_loaned entry children ep eqDone event h
      · rcases List.mem_append.mp h with h | h
        · exact route_events_data_loaned entry children self routeRecorded event h
        · rcases List.mem_append.mp h with h | h
          · exact new_fit_route_events_data_loaned entry children phase fitRecorded event h
          · rcases List.mem_append.mp h with h | h
            · exact selection_events_data_loaned entry children selectionRecorded event h
            · rcases List.mem_append.mp h with h | h
              · exact commit_events_data_loaned entry children installRecorded event h
              · exact commit_events_data_loaned entry children commitRecorded event h

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- Every routing outcome has a concrete first-return trace whose data events
stay in the declared read and write loans. -/
theorem native_complete_data_loaned {s : State} (entry : Entry s enr) (children : CheckedChildren) :
    ∃ t events, Completed s t events ∧ ∀ event ∈ events, DataLoaned s event := by
  by_cases missing : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 = 0#64
  · obtain ⟨ip4,ip6,udp4,udp6,layout⟩ := entry.endpointFields
    have projected := udp_projection_eq layout
    have absent : ∃ ep, udpProjection enr = .ok (0#64,ep) := by
      refine ⟨(Discv5.ENREndpoint.reference
        (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).2,?_⟩
      rw [projected]
      exact congrArg Except.ok (Prod.ext missing rfl)
    exact missing_endpoint_complete_data_loaned entry children absent
  · by_cases localNode : (view s).localId = (decodedRecord s enr).id
    · exact local_node_complete_data_loaned entry children missing localNode
    · cases found : findIndex s enr with
      | none =>
        cases admit : fits (view s) (expectedEndpoint s) (selectedBucket s enr) 0 with
        | false => exact new_denied_complete_data_loaned entry children missing localNode found admit
        | true =>
          cases pick : chosenSlot s (selectedBucket s enr) with
          | none => exact no_slot_complete_data_loaned entry children missing localNode found admit pick
          | some i => exact new_install_complete_data_loaned entry children missing localNode found admit pick
      | some i =>
        by_cases fresh : ((view s).slots i).sequence.toNat < enr.seq.toNat
        · cases allowed : knownPermitted s i with
          | false => exact known_denied_complete_data_loaned entry children missing localNode found fresh allowed
          | true => exact known_refresh_complete_data_loaned entry children missing localNode found fresh allowed
        · have stale : enr.seq.toNat ≤ ((view s).slots i).sequence.toNat := by omega
          exact stale_node_complete_data_loaned entry children missing localNode found stale

theorem native_replay_prefix_data_loaned {s u : State} {events : List Event}
    (entry : Entry s enr) (children : CheckedChildren)
    (headRun : Replay s.pc (continuation s) s events u) :
    ∀ event ∈ events, DataLoaned s event :=
  complete_data_loan_implies_prefix entry children (native_complete_data_loaned entry children) headRun

end Discv5.NodeAdd.ARM64
