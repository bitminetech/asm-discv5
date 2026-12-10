import Models.Discv5NodeAddARM64Contract
import Proofs.Discv5NodeAddARM64Public
import Proofs.Discv5NodeAddARM64LoanRetire

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem AccessRetires.append {base stop : Address} {s u t : State} {xs ys : List Access}
    (first : AccessRetires base stop s xs u) (second : AccessRetires base stop u ys t) :
    AccessRetires base stop s (xs ++ ys) t := by
  induction first with
  | done => exact second
  | next away i live fetch _ ih => exact .next away i live fetch (ih second)

theorem endpoint_access_retires {base child stop outer : Address} {s t : State}
    {events : List Discv5.ENREndpoint.ARM64.Observation}
    (run : Discv5.ENREndpoint.ARM64.Replay child stop s events t)
    (image : ∀ event ∈ events, event.instruction ∈ Discv5.ENREndpoint.ARM64.instructions)
    (away : ∀ event ∈ events, event.pc ≠ outer) :
    AccessRetires base outer s (events.map (fun e => ⟨e.pc,e.read,e.write⟩)) t := by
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
    have noStop : s.pc ≠ outer := by
      have h := away (Discv5.ENREndpoint.ARM64.observe s i) (by simp)
      simp only [Discv5.ENREndpoint.ARM64.observe] at h
      repeat' split at h <;> simp_all
    have rest := ih (fun event member => image event (by simp [member]))
      (fun event member => away event (by simp [member]))
    rw [endpoint_instruction_handler base child i valid] at rest
    have head := AccessRetires.next noStop i running fetch rest
    have eq : (⟨(Discv5.ENREndpoint.ARM64.observe s i).pc, (Discv5.ENREndpoint.ARM64.observe s i).read, (Discv5.ENREndpoint.ARM64.observe s i).write⟩ : Access) = observe s i := by
      simp [Discv5.ENREndpoint.ARM64.instructions] at valid
      rcases valid with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst i <;> rfl
    simpa [eq] using head


theorem copy_access_retires {base child stop outer : Address} {s t : State}
    {events : List Discv5.Copy.ARM64.Observation}
    (run : Discv5.Copy.ARM64.Replay child stop s events t)
    (image : ∀ event ∈ events, event.instruction ∈ Discv5.Copy.ARM64.instructions)
    (away : ∀ event ∈ events, event.pc ≠ outer) :
    AccessRetires base outer s (events.map (fun e => ⟨e.pc,e.read,e.write⟩)) t := by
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
    have noStop : s.pc ≠ outer := by
      have h := away (Discv5.Copy.ARM64.observe s i) (by simp)
      simp only [Discv5.Copy.ARM64.observe] at h
      repeat' split at h <;> simp_all
    have rest := ih (fun event member => image event (by simp [member]))
      (fun event member => away event (by simp [member]))
    rw [copy_instruction_handler base child i valid] at rest
    have head := AccessRetires.next noStop i running fetch rest
    have eq : (⟨(Discv5.Copy.ARM64.observe s i).pc, (Discv5.Copy.ARM64.observe s i).read, (Discv5.Copy.ARM64.observe s i).write⟩ : Access) = observe s i := by
      simp [Discv5.Copy.ARM64.instructions] at valid
      rcases valid with h | h | h | h | h | h | h | h | h | h | h | h <;> subst i <;> rfl
    simpa [eq] using head


theorem zero_access_retires {base child stop outer : Address} {s t : State}
    {events : List Discv5.Zero.ARM64.Observation}
    (run : Discv5.Zero.ARM64.Replay child stop s events t)
    (image : ∀ event ∈ events, event.instruction ∈ Discv5.Zero.ARM64.instructions)
    (away : ∀ event ∈ events, event.pc ≠ outer) :
    AccessRetires base outer s (events.map (fun e => ⟨e.pc,none,e.write⟩)) t := by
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
    have noStop : s.pc ≠ outer := by
      have h := away (Discv5.Zero.ARM64.observe s i) (by simp)
      simp only [Discv5.Zero.ARM64.observe] at h
      repeat' split at h <;> simp_all
    have rest := ih (fun event member => image event (by simp [member]))
      (fun event member => away event (by simp [member]))
    rw [zero_instruction_handler base child i valid] at rest
    have head := AccessRetires.next noStop i running fetch rest
    have eq : (⟨(Discv5.Zero.ARM64.observe s i).pc, none, (Discv5.Zero.ARM64.observe s i).write⟩ : Access) = observe s i := by
      simp [Discv5.Zero.ARM64.instructions] at valid
      rcases valid with h | h | h | h | h | h | h | h | h | h <;> subst i <;> rfl
    simpa [eq] using head

theorem find_access_observe (current : State) (i : Instr)
    (valid : byteWordTraceInstruction i = true) : Discv5.NodeFind.ARM64.observe current i = observe current i := by
  cases i with
  | ldr w sz signed rt addr =>
    cases w <;> cases sz <;> cases signed <;>
      simp_all [byteWordTraceInstruction,observe,Discv5.NodeFind.ARM64.observe,Discv5.Bucket.ARM64.observe]
  | _ =>
    simp_all [byteWordTraceInstruction,observe,Discv5.NodeFind.ARM64.observe,Discv5.Bucket.ARM64.observe]
    all_goals repeat' split at * <;> simp_all

theorem fits_access_observe (current : State) (i : Instr)
    (valid : byteWordTraceInstruction i = true) : Discv5.IPFits.ARM64.observe current i = observe current i := by
  cases i with
  | ldr w sz signed rt addr =>
    cases w <;> cases sz <;> cases signed <;>
      simp_all [byteWordTraceInstruction,observe,Discv5.IPFits.ARM64.observe,Discv5.Bucket.ARM64.observe]
  | _ =>
    simp_all [byteWordTraceInstruction,observe,Discv5.IPFits.ARM64.observe,Discv5.Bucket.ARM64.observe]
    all_goals repeat' split at * <;> simp_all

theorem bucket_access_observe (current : State) (i : Instr)
    (valid : wordTraceInstruction i = true) : Discv5.Bucket.ARM64.observe current i = observe current i := by
  cases i with
  | ldr w sz signed rt addr =>
    cases w <;> cases sz <;> cases signed <;>
      simp_all [wordTraceInstruction,observe,Discv5.Bucket.ARM64.observe,Discv5.Bucket.ARM64.observe]
  | _ =>
    simp_all [wordTraceInstruction,observe,Discv5.Bucket.ARM64.observe,Discv5.Bucket.ARM64.observe]
    all_goals repeat' split at * <;> simp_all

theorem find_access_retires {base child stop outer : Address} {s t : State}
    {events : List Discv5.NodeFind.ARM64.Access}
    (run : NodeFindClassified child stop s events t)
    (away : ∀ event ∈ events, event.pc ≠ outer) : AccessRetires base outer s events t := by
  induction run with
  | done => exact .done _
  | @next current final i trace live inside fetched valid tail ih =>
    have noStop : current.pc ≠ outer := by
      have h := away (Discv5.NodeFind.ARM64.observe current i) (by simp)
      simp only [Discv5.NodeFind.ARM64.observe,Discv5.Bucket.ARM64.observe] at h
      repeat' split at h <;> simp_all
    have fetch : (program base).fetchMem current.mem current.pc = some i := by
      simpa [program,Discv5.NodeFind.ARM64.program,Program.fetchMem,Program.externAt?,
        Program.hookAtOff?,Program.ofWords] using fetched
    have rest := ih (fun event member => away event (by simp [member]))
    have equal : (Discv5.NodeFind.ARM64.program child).evalInst i current = (program base).evalInst i current := rfl
    rw [equal] at rest
    have head := AccessRetires.next noStop i live fetch rest
    simpa [find_access_observe current i valid] using head

theorem bucket_access_retires {base child stop outer : Address} {s t : State}
    {events : List Discv5.Bucket.ARM64.Access}
    (run : BucketClassified child stop s events t)
    (away : ∀ event ∈ events, event.pc ≠ outer) : AccessRetires base outer s events t := by
  induction run with
  | done => exact .done _
  | @next current final i trace live inside fetched valid tail ih =>
    have noStop : current.pc ≠ outer := by
      have h := away (Discv5.Bucket.ARM64.observe current i) (by simp)
      simp only [Discv5.Bucket.ARM64.observe,Discv5.Bucket.ARM64.observe] at h
      repeat' split at h <;> simp_all
    have fetch : (program base).fetchMem current.mem current.pc = some i := by
      simpa [program,Discv5.Bucket.ARM64.program,Program.fetchMem,Program.externAt?,
        Program.hookAtOff?,Program.ofWords] using fetched
    have rest := ih (fun event member => away event (by simp [member]))
    have equal : (Discv5.Bucket.ARM64.program child).evalInst i current = (program base).evalInst i current := rfl
    rw [equal] at rest
    have head := AccessRetires.next noStop i live fetch rest
    simpa [bucket_access_observe current i valid] using head

theorem fits_access_retires {base child stop outer : Address} {s t : State}
    {events : List Discv5.IPFits.ARM64.Access}
    (run : Discv5.IPFits.ARM64.Replay child stop s events t)
    (away : ∀ event ∈ events, event.pc ≠ outer) : AccessRetires base outer s events t := by
  induction run with
  | done => exact .done _
  | @next current final i trace live inside fetched valid tail ih =>
    have noStop : current.pc ≠ outer := by
      have h := away (Discv5.IPFits.ARM64.observe current i) (by simp)
      simp only [Discv5.IPFits.ARM64.observe,Discv5.Bucket.ARM64.observe] at h
      repeat' split at h <;> simp_all
    have fetch : (program base).fetchMem current.mem current.pc = some i := by
      simpa [program,Discv5.IPFits.ARM64.program,Program.fetchMem,Program.externAt?,
        Program.hookAtOff?,Program.ofWords] using fetched
    have rest := ih (fun event member => away event (by simp [member]))
    have equal : (Discv5.IPFits.ARM64.program child).evalInst i current = (program base).evalInst i current := rfl
    rw [equal] at rest
    have head := AccessRetires.next noStop i live fetch rest
    simpa [fits_access_observe current i (fits_trace_instruction i valid)] using head

def equalAccess (e : Discv5.Model.ByteEqual.ARM64.Observation) : Access := ⟨e.1,e.2.map (fun a => (a,1)),none⟩

theorem equal_access_observe (current : State) (site : Fin 11) :
    equalAccess (Discv5.Model.ByteEqual.ARM64.observe Discv5.Model.ByteEqual.ARM64.instructions[site.val]! current) =
      observe current Discv5.Model.ByteEqual.ARM64.instructions[site.val]! := by
  obtain ⟨i,bound⟩ := site
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
  rcases choices with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 <;> subst i <;>
    rfl

theorem equal_access_retires {base child outer : Address} {s t : State}
    {events : List Discv5.Model.ByteEqual.ARM64.Observation} (run : Discv5.Model.ByteEqual.ARM64.Replay child s events t)
    (away : ∀ event ∈ events, event.1 ≠ outer) : AccessRetires base outer s (events.map equalAccess) t := by
  induction run with
  | done => exact .done _
  | @next current final tail site here live fetch rest ih =>
    have fetch' : (program base).fetchMem current.mem current.pc = some Discv5.Model.ByteEqual.ARM64.instructions[site.val]! := by
      simpa [program,Discv5.Model.ByteEqual.ARM64.program,Program.fetchMem,Program.externAt?,
        Program.hookAtOff?,Program.ofWords] using fetch
    have noStop : current.pc ≠ outer := away (Discv5.Model.ByteEqual.ARM64.observe Discv5.Model.ByteEqual.ARM64.instructions[site.val]! current) (by simp)
    have remaining := ih (fun event member => away event (by simp [member]))
    rw [equal_handler base child site] at remaining
    have head := AccessRetires.next noStop Discv5.Model.ByteEqual.ARM64.instructions[site.val]! live fetch' remaining
    simpa only [List.map_cons,equal_access_observe current site] using head

def countAccess (e : Discv5.Model.NodeCount.ARM64.Observation) : Access := ⟨e.1,e.2,none⟩

theorem count_access_observe (current : State) (site : Fin 29) :
    countAccess (Discv5.Model.NodeCount.ARM64.observe Discv5.Model.NodeCount.ARM64.instructions[site.val]! current) =
      observe current Discv5.Model.NodeCount.ARM64.instructions[site.val]! := by
  obtain ⟨i,bound⟩ := site
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 := by omega
  rcases choices with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25 | h26 | h27 | h28 <;> subst i <;>
    rfl

theorem count_access_retires {base child outer : Address} {s t : State}
    {events : List Discv5.Model.NodeCount.ARM64.Observation} (run : Discv5.Model.NodeCount.ARM64.Replay child s events t)
    (away : ∀ event ∈ events, event.1 ≠ outer) : AccessRetires base outer s (events.map countAccess) t := by
  induction run with
  | done => exact .done _
  | @next current final tail site here live fetch rest ih =>
    have fetch' : (program base).fetchMem current.mem current.pc = some Discv5.Model.NodeCount.ARM64.instructions[site.val]! := by
      simpa [program,Discv5.Model.NodeCount.ARM64.program,Program.fetchMem,Program.externAt?,
        Program.hookAtOff?,Program.ofWords] using fetch
    have noStop : current.pc ≠ outer := away (Discv5.Model.NodeCount.ARM64.observe Discv5.Model.NodeCount.ARM64.instructions[site.val]! current) (by simp)
    have remaining := ih (fun event member => away event (by simp [member]))
    rw [count_handler base child site] at remaining
    have head := AccessRetires.next noStop Discv5.Model.NodeCount.ARM64.instructions[site.val]! live fetch' remaining
    simpa only [List.map_cons,count_access_observe current site] using head

@[simp] theorem access_eta (a : Access) : (⟨a.pc,a.read,a.write⟩ : Access) = a := by cases a; rfl

@[simp] theorem map_access_identity (xs : List Access) : xs.map (fun e => e) = xs := by
  induction xs <;> simp_all

theorem child_access_retires {base outer : Address} {s t : State} {kind : Child}
    {events : List (Observation kind)} (children : CheckedChildren)
    (ready : ChildEntry s kind) (completed : ChildCompleted s t kind events)
    (away : ∀ event ∈ events, childEventPC kind event ≠ outer) :
    AccessRetires base outer s (events.map (fun e => eventAccess (.child kind e))) t := by
  cases kind with
  | endpoint => exact endpoint_access_retires completed.1 ((children.endpoint.effects s t events ready completed).2) away
  | zero => exact zero_access_retires completed.1 ((children.zero.effects s t events ready completed).2) away
  | copy => exact copy_access_retires completed.1 ((children.copy.effects s t events ready completed).2) away
  | find =>
    have mapping : events.map (fun e => eventAccess (.child .find e)) = events := by
      clear completed away
      induction events with
      | nil => rfl
      | cons h t ih =>
        simp only [List.map_cons,eventAccess,eventPC,childEventPC,eventRead,eventWrite,access_eta] at *
        exact congrArg (List.cons h) ih
    rw [mapping]
    exact find_access_retires (Discv5.NodeFind.ARM64.classified_completed ready completed) away
  | fits =>
    have mapping : events.map (fun e => eventAccess (.child .fits e)) = events := by
      clear completed away
      induction events with
      | nil => rfl
      | cons h t ih =>
        simp only [List.map_cons,eventAccess,eventPC,childEventPC,eventRead,eventWrite,access_eta] at *
        exact congrArg (List.cons h) ih
    rw [mapping]
    have certified := Discv5.IPFits.ARM64.checked_return ready completed.1 completed.2
    exact fits_access_retires certified.replay away
  | bucket =>
    have mapping : events.map (fun e => eventAccess (.child .bucket e)) = events := by
      clear completed away
      induction events with
      | nil => rfl
      | cons h t ih =>
        simp only [List.map_cons,eventAccess,eventPC,childEventPC,eventRead,eventWrite,access_eta] at *
        exact congrArg (List.cons h) ih
    rw [mapping]
    exact bucket_access_retires (Discv5.Bucket.ARM64.classified_completed ready completed) away
  | equal => exact equal_access_retires completed.1 away
  | count => exact count_access_retires completed.1 away

theorem Replay.accessRetires {base stop : Address} {s t : State} {events : List Event}
    (children : CheckedChildren) (run : Replay base stop s events t)
    (away : ∀ event ∈ events, eventPC event ≠ stop) :
    AccessRetires base stop s (events.map eventAccess) t := by
  induction run with
  | done => exact .done _
  | next _ live inside _ fetched _ ih =>
    have tail := ih (fun event member => away event (by simp [member]))
    exact .next inside _ live fetched tail
  | @child s u t events kind observed site bound pc link ready native tail ih =>
    have childAway : ∀ event ∈ observed, childEventPC kind event ≠ stop := by
      intro event member
      exact away (.child kind event) (by simp [member])
    have rest := ih (fun event member => away event (by simp [member]))
    simpa [List.map_append,List.map_map,Function.comp_def] using
      (child_access_retires children ready native childAway).append rest

/-- Every counted machine prefix has precisely the first observations of the
complete linked execution, even if its endpoint is inside a child. -/
theorem AccessRetires.prefix {base stop : Address} {s u t : State} {events : List Access} {n : Nat}
    (whole : AccessRetires base stop s events t) (atStop : t.pc = stop)
    (segment : RetiresUntil (program base) (fun st => st.pc = stop) n s u) :
    AccessRetires base stop s (events.take n) u := by
  induction whole generalizing n u with
  | done =>
    cases segment with
    | done => exact .done _
    | next away => exact (away atStop).elim
  | @next current final trace initialAway i live fetch rest ih =>
    cases segment with
    | done => exact .done _
    | @next k current next u away step more =>
      cases step_unique base (.exec live fetch) step
      simpa using AccessRetires.next away i live fetch (ih atStop more)

theorem public_native_prefix_access_agrees {a b : State} {left right : EthLib.Networking.Enr.Enr}
    (entryA : Entry a left) (entryB : Entry b right) (children : CheckedChildren)
    (same : PublicEq a b left right) {ua ub : State} {n : Nat}
    (prefixA : RetiresUntil (program a.pc) (fun st => st.pc = continuation a) n a ua)
    (prefixB : RetiresUntil (program b.pc) (fun st => st.pc = continuation b) n b ub) :
    ∃ trace, AccessRetires a.pc (continuation a) a trace ua ∧
      AccessRetires b.pc (continuation b) b trace ub := by
  obtain ⟨af,ta,doneA,_⟩ := native_complete_data_loaned entryA children
  obtain ⟨bf,tb,doneB,_⟩ := native_complete_data_loaned entryB children
  have eq := public_completed_trace_agrees entryA entryB children same doneA doneB
  have runA := doneA.1.accessRetires children (doneA.1.events_away entryA children)
  have runB := doneB.1.accessRetires children (doneB.1.events_away entryB children)
  have partA := runA.prefix doneA.2.1 prefixA
  have partB := runB.prefix doneB.2.1 prefixB
  exact ⟨(ta.map eventAccess).take n,partA,by simpa [eq] using partB⟩

/-- One native execution returns within the uniform retirement cap, and each
of its actual unfinished prefixes has its next fetched instruction granted. -/
theorem native_bounded_progress_with_grants {s : State} (entry : Entry s enr) (children : CheckedChildren) :
    ∃ t events, Executed s t enr events ∧
      RetiresUntil (program s.pc) (fun st => st.pc = continuation s) events.length s t ∧
      events.length ≤ 215171 ∧
      ∀ n u, RetiresUntil (program s.pc) (fun st => st.pc = continuation s) n s u →
        (∃ remaining, n + remaining ≤ 215171 ∧
          RetiresUntil (program s.pc) (fun st => st.pc = continuation s) remaining u t) ∧
        (u.pc ≠ continuation s → ∃ i, (program s.pc).fetchMem u.mem u.pc = some i ∧
          DataLoaned s (.caller (observe u i)) ∧ Discv5.NodeFind.ARM64.hasLocalEffectsOnly i = true ∧
          (∀ a width, (observe u i).read = some (a,width) → u.mem.canRead a width = true) ∧
          (∀ a width, (observe u i).write = some (a,width) → u.mem.canWrite a width = true) ∧
          u.pc.toNat % 4 = 0 ∧ u.mem.canExec u.pc 4 = true ∧
          ∃ r, r ∈ codeRegions s ∧ ∀ j<4, r.Contains (u.pc+BitVec.ofNat 64 j)) := by
  obtain ⟨t,events,executed,finished,bound,progress⟩ := native_bounded_return_and_progress entry children
  exact ⟨t,events,executed,finished,bound,fun n u segment =>
    ⟨progress n u segment,fun inside => native_prefix_loan_grants entry children segment inside⟩⟩

end Discv5.NodeAdd.ARM64
