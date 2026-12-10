import Proofs.Discv5NodeAddARM64Native
import Proofs.Discv5NodeAddARM64Supported
import Proofs.Discv5IPFitsARM64Functional
import Proofs.Discv5BucketARM64Compose
import Equal.Discv5LogDistanceARM64
import Equal.Discv5ByteEqualARM64
import Proofs.Discv5NodeFindARM64Run

set_option linter.unusedSimpArgs false

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false

/-- Every retirement carries the data access observed from its fetched instruction. -/
inductive LoanRetires (initial : State) (base stop : Address) : Nat → State → State → Prop where
  | done (s : State) : LoanRetires initial base stop 0 s s
  | next {n : Nat} {s t : State} (i : Instr) (live : s.status = .Running)
      (away : s.pc ≠ stop) (fetch : (program base).fetchMem s.mem s.pc = some i)
      (loan : DataLoaned initial (.caller (observe s i)))
      (localEffect : Discv5.NodeFind.ARM64.hasLocalEffectsOnly i = true)
      (supported : supportedInstruction i = true)
      (tail : LoanRetires initial base stop n ((program base).evalInst i s) t) :
      LoanRetires initial base stop (n+1) s t

theorem LoanRetires.append {initial : State} {base stop : Address} {n m : Nat} {s u t : State}
    (head : LoanRetires initial base stop n s u) (tail : LoanRetires initial base stop m u t) :
    LoanRetires initial base stop (n+m) s t := by
  induction head with
  | done => simpa using tail
  | next i live away fetch loan localEffect supported _ ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using LoanRetires.next i live away fetch loan localEffect supported (ih tail)

theorem LoanRetires.prefix_next {initial : State} {base stop : Address} {s u t : State} {n total : Nat}
    (whole : LoanRetires initial base stop total s t) (atStop : t.pc = stop)
    (segment : RetiresUntil (program base) (fun st => st.pc = stop) n s u)
    (inside : u.pc ≠ stop) :
    ∃ i, (program base).fetchMem u.mem u.pc = some i ∧ DataLoaned initial (.caller (observe u i)) ∧
      Discv5.NodeFind.ARM64.hasLocalEffectsOnly i = true := by
  induction whole generalizing n u with
  | done =>
    cases segment with
    | done => exact (inside atStop).elim
    | next away => exact (away atStop).elim
  | @next k a t i live away fetch loan localEffect supported rest ih =>
    cases segment with
    | done => exact ⟨i,fetch,loan,localEffect⟩
    | @next j a b u _ step more =>
      cases step_unique base (.exec live fetch) step
      exact ih atStop more inside

theorem linked_local {i : Instr} (member : i ∈ (instructions ++ Discv5.ENREndpoint.ARM64.instructions ++
      Discv5.Model.ByteEqual.ARM64.instructions ++ Discv5.NodeFind.ARM64.instructions ++
      Discv5.IPFits.ARM64.instructions ++ Discv5.Bucket.ARM64.instructions ++
      Discv5.Model.NodeCount.ARM64.instructions ++ Discv5.Zero.ARM64.instructions ++
      Discv5.Copy.ARM64.instructions ++ Discv5.LogDistance.ARM64.instructions ++
      Discv5.IPLAN.ARM64.instructions ++ Discv5.Model.PrefixEqual.ARM64.instructions)) :
    Discv5.NodeFind.ARM64.hasLocalEffectsOnly i = true := linked_images_local_effects i member

theorem linked_supported {i : Instr} (member : i ∈ (instructions ++ Discv5.ENREndpoint.ARM64.instructions ++
      Discv5.Model.ByteEqual.ARM64.instructions ++ Discv5.NodeFind.ARM64.instructions ++
      Discv5.IPFits.ARM64.instructions ++ Discv5.Bucket.ARM64.instructions ++
      Discv5.Model.NodeCount.ARM64.instructions ++ Discv5.Zero.ARM64.instructions ++
      Discv5.Copy.ARM64.instructions ++ Discv5.LogDistance.ARM64.instructions ++
      Discv5.IPLAN.ARM64.instructions ++ Discv5.Model.PrefixEqual.ARM64.instructions)) :
    supportedInstruction i = true := List.all_eq_true.mp linked_images_supported i member

theorem endpoint_observe_loaned (initial current : State) (i : Instr)
    (loan : DataLoaned initial (.child .endpoint (Discv5.ENREndpoint.ARM64.observe current i))) :
    DataLoaned initial (.caller (observe current i)) := by
  cases i <;> simp_all [DataLoaned,eventRead,eventWrite,observe,
    Discv5.ENREndpoint.ARM64.observe,Discv5.Bucket.ARM64.observe]
  all_goals repeat' split at * <;> simp_all

theorem endpoint_loan_retires {initial : State} {base child stop outer : Address} {s t : State}
    {events : List Discv5.ENREndpoint.ARM64.Observation}
    (run : Discv5.ENREndpoint.ARM64.Replay child stop s events t)
    (image : ∀ event ∈ events, event.instruction ∈ Discv5.ENREndpoint.ARM64.instructions)
    (away : ∀ event ∈ events, event.pc ≠ outer)
    (loans : ∀ event ∈ events, DataLoaned initial (.child .endpoint event)) :
    LoanRetires initial base outer events.length s t := by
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
    have head := endpoint_observe_loaned initial s i (loans _ (by simp))
    rw [endpoint_instruction_handler base child i valid] at tail ih
    have localEffect : Discv5.NodeFind.ARM64.hasLocalEffectsOnly i = true := linked_local (by simp [valid])
    have supported : supportedInstruction i = true := linked_supported (by simp [valid])
    apply LoanRetires.next i running noStop fetch head localEffect supported
    apply ih
    · intro event member
      exact image event (by simp [member])
    · intro event member
      exact away event (by simp [member])
    · intro event member
      exact loans event (by simp [member])

theorem copy_observe_loaned (initial current : State) (i : Instr)
    (valid : i ∈ Discv5.Copy.ARM64.instructions)
    (loan : DataLoaned initial (.child .copy (Discv5.Copy.ARM64.observe current i))) :
    DataLoaned initial (.caller (observe current i)) := by
  simp only [Discv5.Copy.ARM64.instructions, List.mem_cons, List.not_mem_nil, or_false] at valid
  rcases valid with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simpa [DataLoaned,eventRead,eventWrite,observe,Discv5.Copy.ARM64.observe,
      Discv5.Bucket.ARM64.observe,Discv5.Copy.ARM64.compare,Discv5.Copy.ARM64.branchToBytes,
      Discv5.Copy.ARM64.storeWord,Discv5.Copy.ARM64.subEight,Discv5.Copy.ARM64.wordBack,Discv5.Copy.ARM64.branchToRet,
      Discv5.Copy.ARM64.storeByte,Discv5.Copy.ARM64.subOne,Discv5.Copy.ARM64.byteBack,Discv5.Copy.ARM64.ret,
      Discv5.Copy.ARM64.loadWord,Discv5.Copy.ARM64.loadByte] using loan

theorem copy_loan_retires {initial : State} {base child stop outer : Address} {s t : State}
    {events : List Discv5.Copy.ARM64.Observation}
    (run : Discv5.Copy.ARM64.Replay child stop s events t)
    (image : ∀ event ∈ events, event.instruction ∈ Discv5.Copy.ARM64.instructions)
    (away : ∀ event ∈ events, event.pc ≠ outer)
    (loans : ∀ event ∈ events, DataLoaned initial (.child .copy event)) :
    LoanRetires initial base outer events.length s t := by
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
    have head := copy_observe_loaned initial s i valid (loans _ (by simp))
    rw [copy_instruction_handler base child i valid] at tail ih
    have localEffect : Discv5.NodeFind.ARM64.hasLocalEffectsOnly i = true := linked_local (by simp [valid])
    have supported : supportedInstruction i = true := linked_supported (by simp [valid])
    apply LoanRetires.next i running noStop fetch head localEffect supported
    apply ih
    · intro event member
      exact image event (by simp [member])
    · intro event member
      exact away event (by simp [member])
    · intro event member
      exact loans event (by simp [member])


theorem zero_observe_loaned (initial current : State) (i : Instr)
    (valid : i ∈ Discv5.Zero.ARM64.instructions)
    (loan : DataLoaned initial (.child .zero (Discv5.Zero.ARM64.observe current i))) :
    DataLoaned initial (.caller (observe current i)) := by
  simp only [Discv5.Zero.ARM64.instructions, List.mem_cons, List.not_mem_nil, or_false] at valid
  rcases valid with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simpa [DataLoaned,eventRead,eventWrite,observe,Discv5.Zero.ARM64.observe,
      Discv5.Bucket.ARM64.observe,Discv5.Zero.ARM64.compare,Discv5.Zero.ARM64.branchToBytes,
      Discv5.Zero.ARM64.storeWord,Discv5.Zero.ARM64.subEight,Discv5.Zero.ARM64.wordBack,Discv5.Zero.ARM64.branchToRet,
      Discv5.Zero.ARM64.storeByte,Discv5.Zero.ARM64.subOne,Discv5.Zero.ARM64.byteBack,Discv5.Zero.ARM64.ret] using loan

theorem zero_loan_retires {initial : State} {base child stop outer : Address} {s t : State}
    {events : List Discv5.Zero.ARM64.Observation}
    (run : Discv5.Zero.ARM64.Replay child stop s events t)
    (image : ∀ event ∈ events, event.instruction ∈ Discv5.Zero.ARM64.instructions)
    (away : ∀ event ∈ events, event.pc ≠ outer)
    (loans : ∀ event ∈ events, DataLoaned initial (.child .zero event)) :
    LoanRetires initial base outer events.length s t := by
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
    have head := zero_observe_loaned initial s i valid (loans _ (by simp))
    rw [zero_instruction_handler base child i valid] at tail ih
    have localEffect : Discv5.NodeFind.ARM64.hasLocalEffectsOnly i = true := linked_local (by simp [valid])
    have supported : supportedInstruction i = true := linked_supported (by simp [valid])
    apply LoanRetires.next i running noStop fetch head localEffect supported
    apply ih
    · intro event member
      exact image event (by simp [member])
    · intro event member
      exact away event (by simp [member])
    · intro event member
      exact loans event (by simp [member])


theorem equal_observe_loaned (initial current : State) (site : Fin 11)
    (loan : DataLoaned initial (.child .equal (Discv5.Model.ByteEqual.ARM64.observe Discv5.Model.ByteEqual.ARM64.instructions[site.val]! current))) :
    DataLoaned initial (.caller (observe current Discv5.Model.ByteEqual.ARM64.instructions[site.val]!)) := by
  obtain ⟨i,bound⟩ := site
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
  rcases choices with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 <;> subst i <;>
    simpa [DataLoaned,eventRead,eventWrite,observe,Discv5.Model.ByteEqual.ARM64.observe,Discv5.Model.ByteEqual.ARM64.instructions,
      Discv5.Bucket.ARM64.observe,Discv5.Model.ByteEqual.ARM64.setup,Discv5.Model.ByteEqual.ARM64.guard,Discv5.Model.ByteEqual.ARM64.body,Discv5.Model.ByteEqual.ARM64.finish] using loan

theorem equal_loan_retires {initial : State} {base child outer : Address} {s t : State}
    {events : List Discv5.Model.ByteEqual.ARM64.Observation}
    (run : Discv5.Model.ByteEqual.ARM64.Replay child s events t)
    (away : ∀ event ∈ events, event.1 ≠ outer)
    (loans : ∀ event ∈ events, DataLoaned initial (.child .equal event)) :
    LoanRetires initial base outer events.length s t := by
  induction run with
  | done => exact .done _
  | @next current final tail site here live fetch rest ih =>
    have fetch' : (program base).fetchMem current.mem current.pc = some Discv5.Model.ByteEqual.ARM64.instructions[site.val]! := by
      simpa [program, Discv5.Model.ByteEqual.ARM64.program, Program.fetchMem, Program.externAt?,
        Program.hookAtOff?, Program.ofWords] using fetch
    have noStop : current.pc ≠ outer := away (Discv5.Model.ByteEqual.ARM64.observe Discv5.Model.ByteEqual.ARM64.instructions[site.val]! current) (by simp)
    have head := equal_observe_loaned initial current site (loans _ (by simp))
    rw [equal_handler base child site] at rest ih
    have member : Discv5.Model.ByteEqual.ARM64.instructions[site.val]! ∈ Discv5.Model.ByteEqual.ARM64.instructions := by
      have fit : site.val < Discv5.Model.ByteEqual.ARM64.instructions.length := site.isLt
      rw [getElem!_pos Discv5.Model.ByteEqual.ARM64.instructions site.val fit]
      exact List.getElem_mem fit
    have localEffect : Discv5.NodeFind.ARM64.hasLocalEffectsOnly Discv5.Model.ByteEqual.ARM64.instructions[site.val]! = true := linked_local (by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr member))))))))))
    have supported := linked_supported (by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr member))))))))))
    apply LoanRetires.next _ live noStop fetch' head localEffect supported
    apply ih
    · intro event member
      exact away event (by simp [member])
    · intro event member
      exact loans event (by simp [member])

theorem count_observe_loaned (initial current : State) (site : Fin 29)
    (loan : DataLoaned initial (.child .count (Discv5.Model.NodeCount.ARM64.observe Discv5.Model.NodeCount.ARM64.instructions[site.val]! current))) :
    DataLoaned initial (.caller (observe current Discv5.Model.NodeCount.ARM64.instructions[site.val]!)) := by
  obtain ⟨i,bound⟩ := site
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 := by omega
  rcases choices with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25 | h26 | h27 | h28 <;> subst i <;>
    simpa [DataLoaned,eventRead,eventWrite,observe,Discv5.Model.NodeCount.ARM64.observe,Discv5.Model.NodeCount.ARM64.instructions,
      Discv5.Bucket.ARM64.observe,Discv5.Model.NodeCount.ARM64.move,Discv5.Model.NodeCount.ARM64.constant,Discv5.Model.NodeCount.ARM64.add,Discv5.Model.NodeCount.ARM64.compare] using loan

theorem count_loan_retires {initial : State} {base child outer : Address} {s t : State}
    {events : List Discv5.Model.NodeCount.ARM64.Observation}
    (run : Discv5.Model.NodeCount.ARM64.Replay child s events t)
    (away : ∀ event ∈ events, event.1 ≠ outer)
    (loans : ∀ event ∈ events, DataLoaned initial (.child .count event)) :
    LoanRetires initial base outer events.length s t := by
  induction run with
  | done => exact .done _
  | @next current final tail site here live fetch rest ih =>
    have fetch' : (program base).fetchMem current.mem current.pc = some Discv5.Model.NodeCount.ARM64.instructions[site.val]! := by
      simpa [program, Discv5.Model.NodeCount.ARM64.program, Program.fetchMem, Program.externAt?,
        Program.hookAtOff?, Program.ofWords] using fetch
    have noStop : current.pc ≠ outer := away (Discv5.Model.NodeCount.ARM64.observe Discv5.Model.NodeCount.ARM64.instructions[site.val]! current) (by simp)
    have head := count_observe_loaned initial current site (loans _ (by simp))
    rw [count_handler base child site] at rest ih
    have member : Discv5.Model.NodeCount.ARM64.instructions[site.val]! ∈ Discv5.Model.NodeCount.ARM64.instructions := by
      have fit : site.val < Discv5.Model.NodeCount.ARM64.instructions.length := site.isLt
      rw [getElem!_pos Discv5.Model.NodeCount.ARM64.instructions site.val fit]
      exact List.getElem_mem fit
    have localEffect : Discv5.NodeFind.ARM64.hasLocalEffectsOnly Discv5.Model.NodeCount.ARM64.instructions[site.val]! = true := linked_local (by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr member))))))
    have supported := linked_supported (by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr member))))))
    apply LoanRetires.next _ live noStop fetch' head localEffect supported
    apply ih
    · intro event member
      exact away event (by simp [member])
    · intro event member
      exact loans event (by simp [member])

/-- Instructions whose read/write observations are represented by the find and
IP-fit child trace format. -/
def byteWordTraceInstruction (i : Instr) : Bool :=
  (match i with
   | .ldr .W32 .B8 false _ _ => true
   | .ldr .W64 .X64 false _ _ => true
   | .ldr .. => false
   | .str .. => false
   | _ => true) && Discv5.NodeFind.ARM64.hasLocalEffectsOnly i && supportedInstruction i

def wordTraceInstruction (i : Instr) : Bool :=
  (match i with
   | .ldr .W64 .X64 false _ _ => true
   | .ldr .. => false
   | .str .. => false
   | _ => true) && Discv5.NodeFind.ARM64.hasLocalEffectsOnly i && supportedInstruction i

theorem fits_trace_instruction (i : Instr) (linked : Discv5.IPFits.ARM64.LinkedInstruction i) :
    byteWordTraceInstruction i = true := by
  have a : Discv5.IPFits.ARM64.instructions.all byteWordTraceInstruction = true := by decide +kernel
  have b : Discv5.IPLAN.ARM64.instructions.all byteWordTraceInstruction = true := by decide +kernel
  have c : Discv5.Model.PrefixEqual.ARM64.instructions.all byteWordTraceInstruction = true := by decide +kernel
  rcases linked with h | h | h
  · exact List.all_eq_true.mp a i h
  · exact List.all_eq_true.mp b i h
  · exact List.all_eq_true.mp c i h

theorem fits_observe_loaned (initial current : State) (i : Instr)
    (valid : byteWordTraceInstruction i = true)
    (loan : DataLoaned initial (.child .fits (Discv5.IPFits.ARM64.observe current i))) :
    DataLoaned initial (.caller (observe current i)) := by
  cases i with
  | ldr w sz signed rt addr =>
    cases w <;> cases sz <;> cases signed <;>
      simp_all [byteWordTraceInstruction,DataLoaned,eventRead,eventWrite,observe,
        Discv5.IPFits.ARM64.observe,Discv5.Bucket.ARM64.observe]
  | _ =>
    simp_all [byteWordTraceInstruction,DataLoaned,eventRead,eventWrite,observe,
      Discv5.IPFits.ARM64.observe,Discv5.Bucket.ARM64.observe]
    all_goals repeat' split at * <;> simp_all

theorem fits_verified_loan_retires {initial : State} {base child stop outer : Address} {s t : State}
    {events : List Discv5.IPFits.ARM64.Access}
    (run : Discv5.IPFits.ARM64.Replay child stop s events t)
    (away : ∀ event ∈ events, event.pc ≠ outer)
    (loans : ∀ event ∈ events, DataLoaned initial (.child .fits event)) :
    LoanRetires initial base outer events.length s t := by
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
    have head := fits_observe_loaned initial current i (fits_trace_instruction i valid) (loans _ (by simp))
    have equal : (Discv5.IPFits.ARM64.program child).evalInst i current =
        (program base).evalInst i current := rfl
    rw [equal] at tail ih
    have localEffect : Discv5.NodeFind.ARM64.hasLocalEffectsOnly i = true := by
      have checked := fits_trace_instruction i valid
      exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2
    have supported : supportedInstruction i = true := (Bool.and_eq_true_iff.mp (fits_trace_instruction i valid)).2
    apply LoanRetires.next i live noStop fetch head localEffect supported
    apply ih
    · intro event member
      exact away event (by simp [member])
    · intro event member
      exact loans event (by simp [member])

theorem fits_completed_loan_retires {initial : State} {base outer : Address} {s t : State}
    {events : List Discv5.IPFits.ARM64.Access}
    (ready : Discv5.IPFits.ARM64.Entry s)
    (done : Discv5.IPFits.ARM64.Completed s t events)
    (away : ∀ event ∈ events, event.pc ≠ outer)
    (loans : ∀ event ∈ events, DataLoaned initial (.child .fits event)) :
    LoanRetires initial base outer events.length s t := by
  have certified := Discv5.IPFits.ARM64.checked_return ready done.1 done.2
  exact fits_verified_loan_retires certified.replay away loans

theorem find_images_traceable :
    Discv5.NodeFind.ARM64.instructions.all byteWordTraceInstruction = true ∧
    Discv5.Model.ByteEqual.ARM64.instructions.all byteWordTraceInstruction = true := by
  constructor <;> decide +kernel

theorem bucket_images_traceable :
    Discv5.Bucket.ARM64.instructions.all wordTraceInstruction = true ∧
    Discv5.LogDistance.ARM64.instructions.all wordTraceInstruction = true := by
  constructor <;> decide +kernel

theorem find_observe_loaned (initial current : State) (i : Instr)
    (valid : byteWordTraceInstruction i = true)
    (loan : DataLoaned initial (.child .find (Discv5.NodeFind.ARM64.observe current i))) :
    DataLoaned initial (.caller (observe current i)) := by
  cases i with
  | ldr w sz signed rt addr =>
    cases w <;> cases sz <;> cases signed <;>
      simp_all [byteWordTraceInstruction,DataLoaned,eventRead,eventWrite,observe,
        Discv5.NodeFind.ARM64.observe,Discv5.Bucket.ARM64.observe]
  | _ =>
    simp_all [byteWordTraceInstruction,DataLoaned,eventRead,eventWrite,observe,
      Discv5.NodeFind.ARM64.observe,Discv5.Bucket.ARM64.observe]
    all_goals repeat' split at * <;> simp_all

theorem bucket_observe_loaned (initial current : State) (i : Instr)
    (valid : wordTraceInstruction i = true)
    (loan : DataLoaned initial (.child .bucket (Discv5.Bucket.ARM64.observe current i))) :
    DataLoaned initial (.caller (observe current i)) := by
  cases i with
  | ldr w sz signed rt addr =>
    cases w <;> cases sz <;> cases signed <;>
      simp_all [wordTraceInstruction,DataLoaned,eventRead,eventWrite,observe,
        Discv5.Bucket.ARM64.observe]
  | _ =>
    simp_all [wordTraceInstruction,DataLoaned,eventRead,eventWrite,observe,
      Discv5.Bucket.ARM64.observe]
    all_goals repeat' split at * <;> simp_all

/-- A child replay with an explicit certificate for each fetched instruction. -/
inductive NodeFindClassified (base stop : Address) : State → List Discv5.NodeFind.ARM64.Access → State → Prop where
  | done (s : State) : NodeFindClassified base stop s [] s
  | next {s t : State} {i : Instr} {trace : List Discv5.NodeFind.ARM64.Access}
      (live : s.status = .Running) (inside : s.pc ≠ stop)
      (fetch : (Discv5.NodeFind.ARM64.program base).fetchMem s.mem s.pc = some i)
      (classed : byteWordTraceInstruction i = true)
      (tail : NodeFindClassified base stop ((Discv5.NodeFind.ARM64.program base).evalInst i s) trace t) :
      NodeFindClassified base stop s (Discv5.NodeFind.ARM64.observe s i :: trace) t

theorem find_classified_loan_retires {initial : State} {base child stop outer : Address} {s t : State}
    {events : List Discv5.NodeFind.ARM64.Access}
    (run : NodeFindClassified child stop s events t)
    (away : ∀ event ∈ events, event.pc ≠ outer)
    (loans : ∀ event ∈ events, DataLoaned initial (.child .find event)) :
    LoanRetires initial base outer events.length s t := by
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
    have head := find_observe_loaned initial current i valid (loans _ (by simp))
    have equal : (Discv5.NodeFind.ARM64.program child).evalInst i current = (program base).evalInst i current := rfl
    rw [equal] at tail ih
    have localEffect : Discv5.NodeFind.ARM64.hasLocalEffectsOnly i = true := by
      have checked := valid
      exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2
    have supported : supportedInstruction i = true := (Bool.and_eq_true_iff.mp valid).2
    apply LoanRetires.next i live noStop fetch head localEffect supported
    apply ih
    · intro event member
      exact away event (by simp [member])
    · intro event member
      exact loans event (by simp [member])

/-- A child replay with an explicit certificate for each fetched instruction. -/
inductive BucketClassified (base stop : Address) : State → List Discv5.Bucket.ARM64.Access → State → Prop where
  | done (s : State) : BucketClassified base stop s [] s
  | next {s t : State} {i : Instr} {trace : List Discv5.Bucket.ARM64.Access}
      (live : s.status = .Running) (inside : s.pc ≠ stop)
      (fetch : (Discv5.Bucket.ARM64.program base).fetchMem s.mem s.pc = some i)
      (classed : wordTraceInstruction i = true)
      (tail : BucketClassified base stop ((Discv5.Bucket.ARM64.program base).evalInst i s) trace t) :
      BucketClassified base stop s (Discv5.Bucket.ARM64.observe s i :: trace) t

theorem bucket_classified_loan_retires {initial : State} {base child stop outer : Address} {s t : State}
    {events : List Discv5.Bucket.ARM64.Access}
    (run : BucketClassified child stop s events t)
    (away : ∀ event ∈ events, event.pc ≠ outer)
    (loans : ∀ event ∈ events, DataLoaned initial (.child .bucket event)) :
    LoanRetires initial base outer events.length s t := by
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
    have head := bucket_observe_loaned initial current i valid (loans _ (by simp))
    have equal : (Discv5.Bucket.ARM64.program child).evalInst i current = (program base).evalInst i current := rfl
    rw [equal] at tail ih
    have localEffect : Discv5.NodeFind.ARM64.hasLocalEffectsOnly i = true := by
      have checked := valid
      exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2
    have supported : supportedInstruction i = true := (Bool.and_eq_true_iff.mp valid).2
    apply LoanRetires.next i live noStop fetch head localEffect supported
    apply ih
    · intro event member
      exact away event (by simp [member])
    · intro event member
      exact loans event (by simp [member])

theorem NodeFindClassified.append {base stop : Address} {s u t : State}
    {left right : List Discv5.NodeFind.ARM64.Access}
    (head : NodeFindClassified base stop s left u) (tail : NodeFindClassified base stop u right t) :
    NodeFindClassified base stop s (left++right) t := by
  induction head with
  | done => exact tail
  | next live inside fetch valid _ ih => exact .next live inside fetch valid (ih tail)

theorem find_single_classified {base stop : Address} {s t : State} {event : Discv5.NodeFind.ARM64.Access}
    (run : Discv5.NodeFind.ARM64.Replay base stop s [event] t)
    (site : Fin 32) (loaded : Discv5.NodeFind.ARM64.ImageLoaded base s.mem)
    (pc : s.pc = base + BitVec.ofNat 64 (4*site.val)) :
    NodeFindClassified base stop s [event] t := by
  cases run with
  | @next current final i tail live inside fetched rest =>
    cases rest with
    | done =>
      have expected : (Discv5.NodeFind.ARM64.program base).fetchMem s.mem s.pc =
          some Discv5.NodeFind.ARM64.instructions[site.val]! := by
        rw [pc]
        exact Discv5.NodeFind.ARM64.fetch_image loaded site
      have eq : i = Discv5.NodeFind.ARM64.instructions[site.val]! := Option.some.inj (fetched.symm.trans expected)
      subst i
      have valid : byteWordTraceInstruction Discv5.NodeFind.ARM64.instructions[site.val]! = true := by
        have member : Discv5.NodeFind.ARM64.instructions[site.val]! ∈ Discv5.NodeFind.ARM64.instructions := by
          have fit : site.val < Discv5.NodeFind.ARM64.instructions.length := site.isLt
          rw [getElem!_pos Discv5.NodeFind.ARM64.instructions site.val fit]
          exact List.getElem_mem fit
        exact List.all_eq_true.mp find_images_traceable.1 _ member
      exact .next live inside fetched valid (.done _)

theorem BucketClassified.append {base stop : Address} {s u t : State}
    {left right : List Discv5.Bucket.ARM64.Access}
    (head : BucketClassified base stop s left u) (tail : BucketClassified base stop u right t) :
    BucketClassified base stop s (left++right) t := by
  induction head with
  | done => exact tail
  | next live inside fetch valid _ ih => exact .next live inside fetch valid (ih tail)

theorem bucket_single_classified {base stop : Address} {s t : State} {event : Discv5.Bucket.ARM64.Access}
    (run : Discv5.Bucket.ARM64.Replay base stop s [event] t)
    (site : Fin 18) (loaded : Discv5.Bucket.ARM64.ImageLoaded base s.mem)
    (pc : s.pc = base + BitVec.ofNat 64 (4*site.val)) :
    BucketClassified base stop s [event] t := by
  cases run with
  | @next current final i tail live inside fetched rest =>
    cases rest with
    | done =>
      have expected : (Discv5.Bucket.ARM64.program base).fetchMem s.mem s.pc =
          some Discv5.Bucket.ARM64.instructions[site.val]! := by
        rw [pc]
        exact Discv5.Bucket.ARM64.image_fetch loaded site
      have eq : i = Discv5.Bucket.ARM64.instructions[site.val]! := Option.some.inj (fetched.symm.trans expected)
      subst i
      have valid : wordTraceInstruction Discv5.Bucket.ARM64.instructions[site.val]! = true := by
        have member : Discv5.Bucket.ARM64.instructions[site.val]! ∈ Discv5.Bucket.ARM64.instructions := by
          have fit : site.val < Discv5.Bucket.ARM64.instructions.length := site.isLt
          rw [getElem!_pos Discv5.Bucket.ARM64.instructions site.val fit]
          exact List.getElem_mem fit
        exact List.all_eq_true.mp bucket_images_traceable.1 _ member
      exact .next live inside fetched valid (.done _)

theorem bucket_classified_saves {s : State} (entry : Discv5.Bucket.ARM64.Entry s)
    (n : Nat) (bound : n ≤ 5) :
    BucketClassified s.pc (Discv5.Bucket.ARM64.continuation s)
      (Discv5.Bucket.ARM64.pushed s 1) (Discv5.Bucket.ARM64.saveTrace s n)
      (Discv5.Bucket.ARM64.pushed s (n+1)) := by
  induction n with
  | zero => exact .done _
  | succ n ih =>
    have positive : 0 < n+1 := by omega
    have fit : n+1 < 6 := by omega
    have loaded := Discv5.Bucket.ARM64.caller_image_after_pushes entry
      (bytes := Discv5.Bucket.ARM64.savedBytes s (n+1)) (by rw [Discv5.Bucket.ARM64.saved_length]; omega)
    have step := bucket_single_classified (Discv5.Bucket.ARM64.save_next entry (n+1) positive fit)
      ⟨n+2,by omega⟩ loaded rfl
    exact (ih (by omega)).append step

theorem bucket_classified_setup {s : State} (entry : Discv5.Bucket.ARM64.Entry s) :
    BucketClassified s.pc (Discv5.Bucket.ARM64.continuation s) s
      (Discv5.Bucket.ARM64.setupTrace s) (Discv5.Bucket.ARM64.pushed s 6) := by
  have first := bucket_single_classified (Discv5.Bucket.ARM64.initial_pair entry) 0 entry.callerImage (by simp)
  have loaded := Discv5.Bucket.ARM64.caller_image_after_pushes entry
    (bytes := Discv5.Bucket.ARM64.savedBytes s 1) (by simp [Discv5.Bucket.ARM64.saved_length])
  have second := bucket_single_classified (Discv5.Bucket.ARM64.assign_fp entry) 1 loaded rfl
  exact first.append (second.append (bucket_classified_saves entry 5 (by decide)))

theorem find_classified_saves {s : State} (entry : Discv5.NodeFind.ARM64.Entry s)
    (n : Nat) (bound : n ≤ 5) :
    NodeFindClassified s.pc (Discv5.NodeFind.ARM64.returnPC s)
      (Discv5.Bucket.ARM64.pushed s 1) (Discv5.Bucket.ARM64.saveTrace s n)
      (Discv5.Bucket.ARM64.pushed s (n+1)) := by
  induction n with
  | zero => exact .done _
  | succ n ih =>
    have positive : 0 < n+1 := by omega
    have fit : n+1 < 6 := by omega
    have loaded := Discv5.NodeFind.ARM64.caller_image_after_pushes entry
      (bytes := Discv5.Bucket.ARM64.savedBytes s (n+1)) (by rw [Discv5.Bucket.ARM64.saved_length]; omega)
    have step := find_single_classified (Discv5.NodeFind.ARM64.save_next entry (n+1) positive fit)
      ⟨n+2,by omega⟩ loaded rfl
    exact (ih (by omega)).append step

theorem find_first_pushed_image {s : State} (entry : Discv5.NodeFind.ARM64.Entry s) :
    Discv5.NodeFind.ARM64.ImageLoaded s.pc (Discv5.Bucket.ARM64.firstPushed s).mem := by
  have mem : (Discv5.Bucket.ARM64.firstPushed s).mem =
      s.mem.writeBytes (Discv5.Bucket.ARM64.stack s).base (Discv5.Bucket.ARM64.savedBytes s 1) := by rfl
  rw [mem]
  exact Discv5.NodeFind.ARM64.caller_image_after_pushes entry (by rw [Discv5.Bucket.ARM64.saved_length]; decide)

theorem find_classified_setup {s : State} (entry : Discv5.NodeFind.ARM64.Entry s) :
    NodeFindClassified s.pc (Discv5.NodeFind.ARM64.returnPC s) s
      (Discv5.Bucket.ARM64.setupTrace s) (Discv5.Bucket.ARM64.pushed s 6) := by
  have first := find_single_classified (Discv5.NodeFind.ARM64.initial_pair entry) 0 entry.callerImage (by simp)
  have second := find_single_classified (Discv5.NodeFind.ARM64.assign_fp entry) 1 (find_first_pushed_image entry) rfl
  exact first.append (second.append (find_classified_saves entry 5 (by decide)))

end Discv5.NodeAdd.ARM64

namespace Discv5.Bucket.ARM64
open Arm64 Discv5.Baseline Discv5.NodeAdd.ARM64

theorem classified_invoke {s : State} (entry : Entry s) :
    BucketClassified s.pc (continuation s) (pushed s 6)
      [⟨s.pc + 28, none, none⟩, ⟨s.pc + 32, none, none⟩] (entered s) := by
  have loaded := caller_image_after_pushes entry (bytes := savedBytes s 6) (by rw [saved_length]; decide)
  have prepare : (program s.pc).evalInst instructions[7]! (pushed s 6) = prepared s := by
    change (program s.pc).evalInst (.addSubImm .W64 .ADD .x0 .x0 72 false) (pushed s 6) = _
    rw [add_imm]
    rfl
  have jump : (program s.pc).evalInst instructions[8]! (prepared s) = entered s := by
    change (((prepared s).writeReg64 .lr ((prepared s).pc + 4#64)).setPC ((prepared s).pc + (-7712#64))) = _
    have pc : (prepared s).pc = s.pc + 32 := by
      change s.pc + 28 + 4 = _
      rw [BitVec.add_assoc]
      rfl
    rw [pc, call_target]
    change ((prepared s).writeReg64 .lr (s.pc + 32 + 4)).setPC (target s.pc) = _
    rw [call_resume]
    rfl
  have first := retire_at (current := pushed s 6) entry 7 loaded entry.running rfl prepare
  have pc : (prepared s).pc = s.pc + 32 := by
    change s.pc + 28 + 4 = _
    rw [BitVec.add_assoc]
    rfl
  have second := retire_at (current := prepared s) entry 8 loaded entry.running pc jump
  have obs : observe (prepared s) instructions[8]! = ⟨s.pc + 32, none, none⟩ := by
    change Access.mk (prepared s).pc none none = _
    rw [pc]
  change Replay s.pc (continuation s) (prepared s) [observe (prepared s) instructions[8]!] (entered s) at second
  rw [obs] at second
  exact (bucket_single_classified first 7 loaded rfl).append
    (bucket_single_classified second 8 loaded pc)


private theorem classified_log_observe (s : State) {i : Instr}
    (member : i ∈ Discv5.LogDistance.ARM64.instructions) :
    observe s i = logAccess (Discv5.LogDistance.ARM64.observe i s) := by
  simp only [Discv5.LogDistance.ARM64.instructions,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> rfl

theorem classified_log_replay {base stop callee : Address} {s t : State}
    {trace : List Discv5.LogDistance.ARM64.Access}
    (replay : Discv5.LogDistance.ARM64.Retires callee s trace t)
    (away : ∀ event ∈ trace, event.1 ≠ stop) :
    BucketClassified base stop s (trace.map logAccess) t := by
  induction replay with
  | done => exact .done _
  | next i running fetched member step _ _ ih =>
    have before := away _ (List.mem_cons_self)
    have tail := ih (fun event belongs => away event (List.mem_cons_of_mem _ belongs))
    rw [← step] at tail
    have valid : wordTraceInstruction i = true := List.all_eq_true.mp bucket_images_traceable.2 _ member
    have path : BucketClassified base stop _ (observe _ i :: _) _ := .next running before fetched valid tail
    simpa only [List.map_cons,classified_log_observe _ member] using path

theorem classified_adjustments {s c : State} (entry : Entry s) (post : AfterCall s c) :
    BucketClassified s.pc (continuation s) c [⟨s.pc + 36, none, none⟩, ⟨s.pc + 40, none, none⟩] (selected c) := by
  have image := caller_image_after_pushes entry (bytes := savedBytes s 6) (by rw [saved_length]; decide)
  have pc : c.pc = s.pc + 36 := post.returned
  have subtract : (program s.pc).evalInst instructions[9]! c = lowered c := subtract_240 s.pc c
  have select : (program s.pc).evalInst instructions[10]! (lowered c) = selected c := select_bucket s.pc c
  have loweredPC : (lowered c).pc = s.pc + 40 := by
    change c.pc + 4 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have startImage : ImageLoaded s.pc c.mem := post.memory.symm ▸ image
  have first := retire_at (current := c) entry 9 startImage post.running pc subtract
  have second := retire_at (current := lowered c) entry 10 startImage post.running loweredPC select
  change Replay s.pc (continuation s) c [Access.mk c.pc none none] (lowered c) at first
  change Replay s.pc (continuation s) (lowered c) [Access.mk (lowered c).pc none none] (selected c) at second
  rw [pc] at first
  rw [loweredPC] at second
  exact (bucket_single_classified first 9 startImage pc).append
    (bucket_single_classified second 10 startImage loweredPC)


theorem classified_restore_next {s c : State} (entry : Entry s) (post : AfterCall s c)
    (n : Nat) (inside : n < 5) :
    BucketClassified s.pc (continuation s) (resetPairPC s.pc (selected c) n)
      [⟨s.pc + BitVec.ofNat 64 (44 + 4 * n), some (slot (stack s).base (2 * (5 - n)), 16), none⟩]
      (resetPairPC s.pc (selected c) (n + 1)) := by
  have mem : (resetPairPC s.pc (selected c) n).mem = s.mem.writeBytes (stack s).base (savedBytes s 6) := post.memory
  have loaded : ImageLoaded s.pc (resetPairPC s.pc (selected c) n).mem := by
    rw [mem]
    exact caller_image_after_pushes entry (by rw [saved_length]; decide)
  have pc : (resetPairPC s.pc (selected c) n).pc = s.pc + BitVec.ofNat 64 (4 * (11+n)) := by
    simp only [resetPairPC,State.setPC]
    congr 2 <;> omega
  exact bucket_single_classified (restore_next entry post n inside) ⟨11+n,by omega⟩ loaded pc

theorem classified_restore_five {s c : State} (entry : Entry s) (post : AfterCall s c) :
    BucketClassified s.pc (continuation s) (selected c) (restorationTrace s) (resetPairPC s.pc (selected c) 5) := by
  have start : selected c = resetPairPC s.pc (selected c) 0 := by
    have pc : (selected c).pc = s.pc + 44 := by
      change c.pc + 4 + 4 = s.pc + 44
      rw [post.returned]
      change s.pc + 36 + 4 + 4 = s.pc + 44
      rw [BitVec.add_assoc,BitVec.add_assoc]
      rfl
    unfold resetPairPC
    change selected c = (selected c).setPC (s.pc + 44)
    rw [← pc]
    cases selected c <;> rfl
  rw [start]
  exact (classified_restore_next entry post 0 (by decide)).append
    ((classified_restore_next entry post 1 (by decide)).append
    ((classified_restore_next entry post 2 (by decide)).append
    ((classified_restore_next entry post 3 (by decide)).append
      (classified_restore_next entry post 4 (by decide)))))

set_option maxHeartbeats 500000 in
theorem classified_restore_return {s c : State} (entry : Entry s) (post : AfterCall s c) :
    BucketClassified s.pc (continuation s) (resetPairPC s.pc (selected c) 5) (returnTrace s) (finished s c) := by
  let u := resetPairPC s.pc (selected c) 5
  have mem : u.mem = s.mem.writeBytes (stack s).base (savedBytes s 6) := post.memory
  have spine : u.sp = (stack s).base := post.stackPointer
  have aligned : u.spAligned = true := sp_aligned (by rw [spine]; exact stack_aligned entry)
  have image := caller_image_after_pushes entry (bytes := savedBytes s 6) (by rw [saved_length]; decide)
  have loaded : ImageLoaded s.pc u.mem := mem.symm ▸ image
  have slot0 : slot (stack s).base 0 = (stack s).base := BitVec.add_zero _
  have slot1 : slot (stack s).base 1 = (stack s).base + 8#64 := rfl
  have left : u.mem.canRead u.sp 8 = true := by
    have grant := saved_readable entry 6 (k := 0) (by decide)
    rw [slot0] at grant
    rw [mem, spine]
    exact grant
  have right : u.mem.canRead (u.sp + 8) 8 = true := by
    have grant := saved_readable entry 6 (k := 1) (by decide)
    rw [slot1] at grant
    rw [mem, spine]
    exact grant
  have restore : (program s.pc).evalInst instructions[16]! u = restored s c := by
    change (program s.pc).evalInst (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96)) u = _
    rw [load_last _ _ aligned left right]
    unfold loadPair
    obtain ⟨fp, lr⟩ := saved_pair s 6 (by decide) (k := 0) (by decide)
    change (s.mem.writeBytes (stack s).base (savedBytes s 6)).read64 (slot (stack s).base 0) =
      s.readReg64 (.gpr 29) at fp
    change (s.mem.writeBytes (stack s).base (savedBytes s 6)).read64 (slot (stack s).base 1) =
      s.readReg64 .lr at lr
    rw [slot0] at fp
    rw [slot1] at lr
    change ((((u.writeReg64 .sp (u.sp + 96#64)).writeReg64 (.gpr 29) (u.mem.read64 u.sp)).writeReg64
      .lr (u.mem.read64 (u.sp + 8#64))).advancePC) = _
    rw [mem, spine, fp, lr]
    have popped : (stack s).base + 96#64 = s.sp := by
      change s.sp - 96#64 + 96#64 = s.sp
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, show -96#64 + 96#64 = 0#64 by decide, BitVec.add_zero]
    rw [popped]
    have pc : (s.pc + 64#64) + 4#64 = s.pc + 68#64 := by rw [BitVec.add_assoc]; rfl
    simp only [u, resetPairPC, restored, State.advancePC, State.setPC, State.writeReg64, pc]
    rfl
  have restoredImage : ImageLoaded s.pc (restored s c).mem := post.memory.symm ▸ image
  have branch : (program s.pc).evalInst instructions[17]! (restored s c) = finished s c := by
    change (restored s c).setPC ((restored s c).readReg64 .lr) = _
    rfl
  have first := retire_at (current := u) entry 16 loaded post.running rfl restore
  have second := retire_at (current := restored s c) entry 17 restoredImage post.running rfl branch
  change Replay s.pc (continuation s) u [⟨s.pc + 64, some (u.sp, 16), none⟩] (restored s c) at first
  rw [spine] at first
  exact (bucket_single_classified first 16 loaded rfl).append
    (bucket_single_classified second 17 restoredImage rfl)


theorem classified_completed {s t : State} {events : List Access}
    (entry : Entry s) (completed : Completed s t events) :
    BucketClassified s.pc (continuation s) s events t := by
  let proof := _root_.ARM64.discv5_log_distance.equal
  obtain ⟨c,log,run,_,witness⟩ := completed_witness proof entry
  obtain ⟨same,traceEq⟩ := completed.1.unique witness.1 completed.2 witness.2
  subst t
  subst events
  have post := after_call proof entry run
  have ⟨granted,_⟩ := proof.memorySafety _ _ _ (log_entry entry) run
  have away : ∀ event ∈ log, event.1 ≠ continuation s := by
    intro event seen forbidden
    have here := (granted event seen).1 0 (by decide)
    have inCode : (calleeCode s).Contains event.1 := by simpa using here
    exact entry.continuationSeparate.2 (forbidden ▸ inCode)
  have head := (bucket_classified_setup entry).append (classified_invoke entry)
  have middle := classified_log_replay (base:=s.pc) run.1 away
  have tail := (classified_adjustments entry post).append
    ((classified_restore_five entry post).append (classified_restore_return entry post))
  exact (head.append middle).append tail

end Discv5.Bucket.ARM64

namespace Discv5.NodeFind.ARM64
open Arm64 Discv5.Baseline
open Discv5.NodeAdd.ARM64 (NodeFindClassified find_single_classified find_classified_setup)
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)
open Discv5.Bucket.ARM64 (pushed setupTrace offset_in savedBytes saved_length saveOrder slot slot_second saved_pair loadPair load_offset load_last sp_aligned)
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

theorem cursor_classify {initial s t : State} {i : Site} {e : Access}
    (entry : Entry initial) (cursor : Cursor initial i s)
    (run : Replay initial.pc (returnPC initial) s [e] t) :
    NodeFindClassified initial.pc (returnPC initial) s [e] t := by
  have image := caller_image_after_pushes entry (bytes := Discv5.Bucket.ARM64.savedBytes initial 6)
    (by rw [Discv5.Bucket.ARM64.saved_length]; decide)
  exact find_single_classified run i (cursor.mem.symm ▸ image) cursor.pc

private theorem classified_equal_compatible (base callee : Address) (s : State) (i : Fin 11) :
    let op := Discv5.Model.ByteEqual.ARM64.instructions[i.val]!
    ((program base).evalInst op s = (Discv5.Model.ByteEqual.ARM64.program callee).evalInst op s) ∧
    observe s op =
      (let e := Discv5.Model.ByteEqual.ARM64.observe op s
       ⟨e.1, e.2.map (fun a => (a, 1)), none⟩) := by
  have ix : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨
    i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 := by omega
  rcases ix with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
  all_goals rw [eq]; exact ⟨rfl, rfl⟩


private theorem classified_inline_equal {initial s t : State} {trace : List Discv5.Model.ByteEqual.ARM64.Observation}
    (entry : Entry initial)
    (callee : Discv5.Model.ByteEqual.ARM64.Replay (target initial.pc) s trace t) :
    NodeFindClassified initial.pc (returnPC initial) s
      (trace.map (fun e => ⟨e.1, e.2.map (fun a => (a, 1)), none⟩)) t := by
  induction callee with
  | done => exact .done _
  | @next before after tail i atPC live fetched _ ih =>
    have bound : 4 * i.val < (calleeCode initial).size := by
      change 4 * i.val < 44
      have := i.isLt
      omega
    have inside : (calleeCode initial).Contains before.pc := by
      rw [atPC]
      exact offset_in entry.calleeValid bound
    have compatible := classified_equal_compatible initial.pc (target initial.pc) before i
    simp only [List.map_cons, ← compatible.2]
    have member : Discv5.Model.ByteEqual.ARM64.instructions[i.val]! ∈ Discv5.Model.ByteEqual.ARM64.instructions := by
      have fit : i.val < Discv5.Model.ByteEqual.ARM64.instructions.length := i.isLt
      rw [getElem!_pos Discv5.Model.ByteEqual.ARM64.instructions i.val fit]
      exact List.getElem_mem fit
    have valid := List.all_eq_true.mp Discv5.NodeAdd.ARM64.find_images_traceable.2 _ member
    exact .next live (fun eq => entry.returnOutside.2 (eq ▸ inside)) fetched valid (compatible.1.symm ▸ ih)


private theorem equal_frame {s t : State} (kept : Discv5.Model.ByteEqual.ARM64.Preserves s t) :
    CoreFrame s t := by
  have ambientEq := congrArg ARM64.ambient kept.ambientEq
  refine ⟨ambientEq, ?_⟩
  intro i preserved
  have allowed (r : BitVec 5) (h : clobbered r = true) : i ≠ r := by
    intro same
    subst i
    rw [h] at preserved
    contradiction
  by_cases zero : i = 31#5
  · subst i
    rfl
  · simpa only [State.readReg64, show (i == 31#5) = false from beq_eq_false_iff_ne.mpr zero,
      Bool.false_eq_true, if_false] using kept.registers i
      (allowed 0 rfl) (allowed 1 rfl) (allowed 2 rfl) (allowed 3 rfl) (allowed 4 rfl) (allowed 5 rfl)

private theorem equal_read {s t : State} (kept : Discv5.Model.ByteEqual.ARM64.Preserves s t)
    (i : BitVec 5) (lo : 5 < i.toNat) (valid : i ≠ 31#5) :
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  have neq (j : BitVec 5) (small : j.toNat ≤ 5) : i ≠ j := by
    intro eq
    rw [eq] at lo
    omega
  simpa only [State.readReg64, show (i == 31#5) = false from beq_eq_false_iff_ne.mpr valid,
    Bool.false_eq_true, if_false] using kept.registers i
    (neq 0 (by decide)) (neq 1 (by decide)) (neq 2 (by decide))
    (neq 3 (by decide)) (neq 4 (by decide)) (neq 5 (by decide))

private theorem slot_identifier_valid {initial : State} (entry : Entry initial) {index : Nat}
    (listed : index < slotCount) : (Region.mk (slotAddress (table initial) index + 0#64) 32).Valid := by
  have extent := table_valid entry
  change (table initial).toNat + slotCount * slotSize ≤ 2^64 at extent
  unfold slotCount at extent listed
  unfold slotSize at extent
  have inside : index * 448 < 2^64 := by omega
  have slotNat : (slotAddress (table initial) index).toNat = (table initial).toNat + index * 448 := by
    unfold slotAddress slotSize
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt inside, Nat.mod_eq_of_lt (by omega)]
  change (slotAddress (table initial) index + 0#64).toNat + 32 ≤ 2^64
  rw [BitVec.toNat_add, slotNat]
  change ((table initial).toNat + index * 448 + 0) % 2^64 + 32 ≤ 2^64
  rw [Nat.mod_eq_of_lt (by omega)]
  omega


theorem classified_call_compare {initial s : State} (callee : CheckedCompare) (entry : Entry initial) (cursor : Cursor initial 17 s)
    (index : Nat) (listed : index < slotCount)
    (active : occupied initial.mem (slotAddress (table initial) index) = true)
    (left : s.readReg64 .x0 = slotAddress (table initial) index + 0#64)
    (right : s.readReg64 .x1 = needle initial)
    (length : s.readReg64 .x2 = 32#64) :
    ∃ t, NodeFindClassified initial.pc (returnPC initial) s
      (⟨sitePC initial.pc 17, none, none⟩ ::
        compareEvents initial.pc (slotAddress (table initial) index + 0#64) (needle initial)) t ∧
      Cursor initial 18 t ∧
      t.readReg64 .x0 = Discv5.Reference.byteEqual (slotData initial index).identifier (request initial) 32 ∧
      ∀ i : BitVec 5, 5 < i.toNat → i ≠ 30#5 → t.readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  let entered := writeAt s 30 (resume initial.pc) (target initial.pc)
  have branch : (program initial.pc).evalInst instructions[17]! s = entered := by
    change ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7876#64))) = _
    rw [cursor.pc, branch_target, branch_resume]
    rfl
  have head := cursor.instruction entry branch
    (show observe s instructions[17]! = ⟨sitePC initial.pc 17, none, none⟩ from
      congrArg (fun p => (⟨p, none, none⟩ : Access)) cursor.pc)
  have eleft : entered.regs.read 0#5 = slotAddress (table initial) index + 0#64 :=
    (write_other s 30 0 _ _ (by decide)).trans left
  have eright : entered.regs.read 1#5 = needle initial :=
    (write_other s 30 1 _ _ (by decide)).trans right
  have esize : entered.regs.read 2#5 = 32#64 :=
    (write_other s 30 2 _ _ (by decide)).trans length
  have emem : entered.mem = spilled initial := cursor.mem
  have image : Discv5.Model.ByteEqual.ARM64.ImageLoaded entered.pc entered.mem := by
    change Discv5.Model.ByteEqual.ARM64.ImageLoaded (target initial.pc) entered.mem
    rw [emem]
    exact callee_image_after_pushes entry (by rw [saved_length]; decide)
  have aRead : Discv5.Model.ByteEqual.ARM64.readable entered.mem (entered.regs.read 0#5)
      (entered.regs.read 2#5).toNat := by
    rw [esize, eleft, emem]
    exact fun i hi => (identifier_spill entry listed active i hi).1
  have bRead : Discv5.Model.ByteEqual.ARM64.readable entered.mem (entered.regs.read 1#5)
      (entered.regs.read 2#5).toNat := by
    rw [esize, eright, emem]
    exact fun i hi => (needle_spill entry i hi).1
  have savedLink : entered.regs.read 30#5 = resume initial.pc := write_same s 30 _ _ (by decide)
  have returnSite : resume initial.pc = sitePC initial.pc 18 := rfl
  have callerImage : ImageLoaded initial.pc entered.mem := by
    rw [emem]
    exact caller_image_after_pushes entry (by rw [saved_length]; decide)
  have outside (i : Fin 11) : entered.regs.read 30#5 ≠ entered.pc + BitVec.ofNat 64 (4 * i.val) := by
    intro eq
    have caller : (callerCode initial).Contains (resume initial.pc) :=
      offset_in entry.callerValid (by decide : 72 < 128)
    have calleePC : (calleeCode initial).Contains (entered.pc + BitVec.ofNat 64 (4 * i.val)) :=
      offset_in entry.calleeValid (by change 4 * i.val < 44; have := i.isLt; omega)
    exact entry.separateCode _ calleePC ((savedLink.symm.trans eq) ▸ caller)
  have checkedEntry : Discv5.Requirements.ByteEqual.ARM64.Entry entered := by
    refine ⟨image, entry.calleeValid, cursor.live, ?_, ?_, aRead, bRead, ?_, ?_, ?_, outside⟩
    · unfold Discv5.Requirements.ByteEqual.ARM64.leftExtent Discv5.Requirements.ByteEqual.ARM64.left
        Discv5.Requirements.ByteEqual.ARM64.count
      rw [eleft, esize]
      exact slot_identifier_valid entry listed
    · unfold Discv5.Requirements.ByteEqual.ARM64.rightExtent Discv5.Requirements.ByteEqual.ARM64.right
        Discv5.Requirements.ByteEqual.ARM64.count
      rw [eright, esize]
      exact entry.needleValid
    · change s.sp.toNat % 16 = 0
      rw [cursor.sp]
      exact stack_aligned entry
    · unfold Discv5.Requirements.ByteEqual.ARM64.returnPC
      rw [savedLink, returnSite]
      exact (callerImage 18).1
    · unfold Discv5.Requirements.ByteEqual.ARM64.returnPC
      rw [savedLink, returnSite]
      exact (callerImage 18).2.1
  obtain ⟨exec, _, returned, _⟩ :=
    Discv5.Model.ByteEqual.ARM64.replay entered image cursor.live aRead bRead
  let t := Discv5.Model.ByteEqual.ARM64.executeCall entered
  have checkedCompletion : Discv5.Requirements.ByteEqual.ARM64.Completed entered t
      (Discv5.Model.ByteEqual.ARM64.callTrace entered.pc (entered.regs.read 0#5)
        (entered.regs.read 1#5) (entered.regs.read 2#5).toNat) :=
    ⟨exec, returned⟩
  have value := callee.reference entered t _ checkedEntry checkedCompletion
  change t.regs.read 0#5 = Discv5.Requirements.ByteEqual.ARM64.referenceResult entered at value
  unfold Discv5.Requirements.ByteEqual.ARM64.referenceResult Discv5.Requirements.ByteEqual.ARM64.left
    Discv5.Requirements.ByteEqual.ARM64.right Discv5.Requirements.ByteEqual.ARM64.count at value
  obtain ⟨returnVerified, kept, _⟩ := callee.abi entered t _ checkedEntry checkedCompletion
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · have native := classified_inline_equal entry exec
    rw [eleft, eright, esize] at native
    exact (cursor_classify entry cursor head).append native
  · change t.pc = entered.regs.read 30#5 at returnVerified
    rw [savedLink] at returnVerified
    exact ⟨returnVerified, kept.status.trans cursor.live, kept.memory.trans emem, kept.stack.trans cursor.sp,
      cursor.frame.trans ((core_write s 30 _ _ (by decide)).trans (equal_frame kept))⟩
  · rw [eleft, eright, esize, emem] at value
    refine value.trans ?_
    unfold Discv5.Reference.byteEqual
    congr 1
    simp only [List.all_eq_true, List.mem_range, show (32#64).toNat = 32 from rfl, beq_iff_eq]
    apply propext
    apply forall_congr'
    intro i
    apply imp_congr_right
    intro hi
    have a := (identifier_spill entry listed active i hi).2
    have b := (needle_spill entry i hi).2
    rw [show (spilled initial).read8 (slotAddress (table initial) index + 0#64 + BitVec.ofNat 64 i) =
      (slotData initial index).identifier i from a]
    rw [show (spilled initial).read8 (needle initial + BitVec.ofNat 64 i) = request initial i from b]
  · intro i lo valid
    by_cases zr : i = 31#5
    · subst i
      rfl
    · exact (equal_read kept i lo zr).trans (write_other s 30 i _ _ valid)


theorem classified_prepare {s : State} (entry : Entry s) :
    ∃ t, NodeFindClassified s.pc (returnPC s) s (prepareTrace s) t ∧ LoopState s t 12 0 slotCount := by
  let first := pushed s 6
  have firstCursor : Cursor s 7 first := by
    have stackBase : (Discv5.Bucket.ARM64.stack s).base = (stack s).base := rfl
    have memory : first.mem = s.mem.writeBytes (Discv5.Bucket.ARM64.stack s).base
        (Discv5.Bucket.ARM64.savedBytes s 6) := rfl
    have sp : first.sp = (Discv5.Bucket.ARM64.stack s).base := rfl
    have pc : first.pc = sitePC s.pc 7 := rfl
    rw [stackBase] at memory sp
    have running : first.status = .Running := by
      change s.status = .Running
      exact entry.running
    have stored : first.mem = spilled s := by
      unfold spilled
      exact memory
    refine ⟨pc, running, stored, sp, ?_⟩
    refine ⟨?_, ?_⟩
    · unfold first pushed ambient
      rfl
    · intro r keep
      have avoid (h : r = 29#5) : False := by
        subst r
        contradiction
      by_cases zr : r = 31#5
      · subst r
        rfl
      · have neqZero : (r == 31#5) = false := beq_eq_false_iff_ne.mpr zr
        simp only [first, pushed, State.readReg64, State.setPC, State.setMem, State.writeReg64,
          RegFile.read, RegFile.write, neqZero, Bool.false_eq_true, if_false]
        simp
        intro bad
        exact (avoid bad).elim
  let t8 := writeAt first 28 (first.readReg64 .x0) (sitePC s.pc 8)
  let t9 := writeAt t8 19 (t8.readReg64 .x1) (sitePC s.pc 9)
  have move8 := firstCursor.moveAt (j := 8) entry 28 0 (by decide) (by decide) rfl rfl
  have c8 : Cursor s 8 t8 := move8.2
  have move9 := c8.moveAt (j := 9) entry 19 1 (by decide) (by decide) rfl rfl
  have c9 : Cursor s 9 t9 := move9.2
  have contextAddress : t9.readReg64 (.gpr 28) + 8#64 = context s := by
    unfold t9
    rw [write_other _ _ _ _ _ (by decide)]
    unfold t8
    rw [write_same _ _ _ _ (by decide)]
    rfl
  have readable : t9.mem.canRead (context s) 8 = true := by
    rw [c9.mem]
    exact (context_spill entry).1
  let t10 := writeAt t9 9 (t9.mem.read64 (context s)) (sitePC s.pc 10)
  have load := c9.loadWordAt (j := 10) entry 9 28 8 (context s) (by decide) (by decide) contextAddress readable rfl rfl
  have c10 : Cursor s 10 t10 := load.2
  have stateWord : t10.readReg64 (.gpr 9) = s.mem.read64 (context s) := by
    unfold t10
    rw [write_same _ _ _ _ (by decide), c9.mem]
    exact (context_spill entry).2
  let t11 := writeAt t10 20 (t10.readReg64 (.gpr 9) + 2096#64) (sitePC s.pc 11)
  have addition := c10.addAt (j := 11) entry 20 9 2096 (by decide) (by decide) rfl rfl
  let t12 := writeAt t11 21 442 (sitePC s.pc 12)
  have remaining := addition.2.constantAt (j := 12) entry 21 442 (by decide) (by decide) rfl rfl
  refine ⟨t12, (find_classified_setup entry).append ((((cursor_classify entry firstCursor move8.1).append
    (cursor_classify entry c8 move9.1)).append (cursor_classify entry c9 load.1)).append
    ((cursor_classify entry c10 addition.1).append (cursor_classify entry addition.2 remaining.1))),
    remaining.2, rfl, ?_, rfl⟩
  change t11.readReg64 (.gpr 20) = table s + 0#64
  rw [write_same _ _ _ _ (by decide), stateWord, BitVec.add_zero]
  rfl



private theorem match_active (s : State) (i : Nat)
    (active : occupied s.mem (slotAddress (table s) i) = true) :
    qualifies (request s) (slotData s i) =
      (Discv5.Reference.byteEqual (slotData s i).identifier (request s) 32 == 1#64) := by
  change (occupied s.mem (slotAddress (table s) i) &&
      (Discv5.Reference.byteEqual (slotData s i).identifier (request s) 32 == 1#64)) = _
  rw [active]
  rfl

private theorem equal_or_zero (a b : Nat → BitVec 8) (n : Nat) :
    (Discv5.Reference.byteEqual a b n == 0#64) = !(Discv5.Reference.byteEqual a b n == 1#64) := by
  unfold Discv5.Reference.byteEqual
  split <;> rfl

theorem classified_probe {initial first : State} (callee : CheckedCompare) (entry : Entry initial) {index count : Nat}
    (listed : index < slotCount) (ready : LoopState initial first 12 index count) :
    ∃ t, NodeFindClassified initial.pc (returnPC initial) first
      (probeTrace initial index ++
        if qualifies (request initial) (slotData initial index) then [event initial.pc 19, event initial.pc 20] else []) t ∧
      (if qualifies (request initial) (slotData initial index) then
        Cursor initial 25 t ∧ t.readReg64 .x0 = slotAddress (table initial) index
       else LoopState initial t 21 index count) := by
  let p := slotAddress (table initial) index
  let marker := initial.mem.read8 (p + 104#64)
  have readable : first.mem.canRead (p + 104#64) 1 = true := by
    rw [ready.cursor.mem]
    exact (marker_spill entry listed).1
  have address : first.readReg64 (.gpr 20) + 104#64 = p + 104#64 := by rw [ready.slot]
  obtain ⟨h12, c13⟩ := ready.cursor.loadByteAt (j := 13) entry 9 20 104 (p + 104#64)
    (by decide) (by decide) address readable rfl rfl
  have h12 := cursor_classify entry ready.cursor h12
  let tested := writeAt first 9 ((first.mem.read8 (p + 104#64)).zeroExtend 64) (sitePC initial.pc 13)
  have markerTest : tested.readReg .W32 (.gpr 9) = marker.zeroExtend 64 := by
    have reg := write_same first 9 ((first.mem.read8 (p + 104#64)).zeroExtend 64) (sitePC initial.pc 13) (by decide)
    change ((tested.readReg64 (.gpr 9)).truncate 32).zeroExtend 64 = _
    have same : (spilled initial).read8 (p + 104#64) = marker := (marker_spill entry listed).2
    rw [reg, ready.cursor.mem, same]
    simp [marker]
  by_cases free : marker = 0#8
  · have test : (tested.readReg .W32 (.gpr 9) == 0#64) = true := by rw [markerTest, free]; rfl
    obtain ⟨h13, c21⟩ := c13.cbzAt (j := 21) entry .W32 9 32 true rfl test rfl
    have h13 := cursor_classify entry c13 h13
    have inactive : occupied initial.mem p = false := by
      change (marker != 0#8) = false
      simp [free]
    have reject : qualifies (request initial) (slotData initial index) = false := by
      change (occupied initial.mem p && _) = false
      rw [inactive]
      rfl
    refine ⟨tested.setPC (sitePC initial.pc 21), ?_, ?_⟩
    · have path := h12.append h13
      simpa [probeTrace, p, inactive, reject, event] using path
    · rw [reject]
      exact ⟨c21, ready.needle, ready.slot, ready.count⟩
  · have test : (tested.readReg .W32 (.gpr 9) == 0#64) = false := by
      rw [markerTest]
      apply beq_eq_false_iff_ne.mpr
      intro hz
      exact free (by simpa using congrArg (BitVec.setWidth 8) hz)
    obtain ⟨h13, c14⟩ := c13.cbzAt (j := 14) entry .W32 9 32 false rfl test rfl
    have h13 := cursor_classify entry c13 h13
    obtain ⟨h14, c15⟩ := c14.moveAt (j := 15) entry 0 20 (by decide) (by decide) rfl rfl
    have h14 := cursor_classify entry c14 h14
    obtain ⟨h15, c16⟩ := c15.moveAt (j := 16) entry 1 19 (by decide) (by decide) rfl rfl
    have h15 := cursor_classify entry c15 h15
    obtain ⟨h16, c17⟩ := c16.constantAt (j := 17) entry 2 32 (by decide) (by decide) rfl rfl
    have h16 := cursor_classify entry c16 h16
    have active : occupied initial.mem p = true := by
      change (marker != 0#8) = true
      simp [free]
    obtain ⟨u, callee, c18, result, same⟩ :=
      classified_call_compare callee entry c17 index listed active
        (by change first.readReg64 (.gpr 20) = p + 0#64; rw [BitVec.add_zero]; exact ready.slot) ready.needle rfl
    have identifier : u.readReg64 (.gpr 19) = needle initial :=
      (same 19 (by decide) (by decide)).trans ready.needle
    have slot : u.readReg64 (.gpr 20) = p :=
      (same 20 (by decide) (by decide)).trans ready.slot
    have remains : u.readReg64 (.gpr 21) = BitVec.ofNat 64 count :=
      (same 21 (by decide) (by decide)).trans ready.count
    have probeResult : (u.readReg .W64 .x0 == 0#64) =
        !(qualifies (request initial) (slotData initial index)) := by
      change (u.readReg64 .x0 == 0#64) = _
      rw [result, match_active initial index active, equal_or_zero]
    have prefixRun := (((h12.append h13).append h14).append h15).append (h16.append callee)
    cases q : qualifies (request initial) (slotData initial index)
    · obtain ⟨h18, c21⟩ := c18.cbzAt (j := 21) entry .W64 0 12 true rfl
        (probeResult.trans (congrArg Bool.not q)) rfl
      have h18 := cursor_classify entry c18 h18
      refine ⟨u.setPC (sitePC initial.pc 21), ?_, ?_⟩
      · simpa [probeTrace, p, active, q, event, List.append_assoc] using prefixRun.append h18
      · simp only [Bool.false_eq_true, if_false]
        exact ⟨c21, identifier, slot, remains⟩
    · obtain ⟨h18, c19⟩ := c18.cbzAt (j := 19) entry .W64 0 12 false rfl
        (probeResult.trans (congrArg Bool.not q)) rfl
      have h18 := cursor_classify entry c18 h18
      obtain ⟨h19, c20⟩ := c19.moveAt (j := 20) entry 0 20 (by decide) (by decide) rfl rfl
      have h19 := cursor_classify entry c19 h19
      obtain ⟨h20, c25⟩ := c20.jumpAt (j := 25) entry 20 rfl rfl
      have h20 := cursor_classify entry c20 h20
      let selected := writeAt (u.setPC (sitePC initial.pc 19)) 0
        ((u.setPC (sitePC initial.pc 19)).readReg64 (.gpr 20)) (sitePC initial.pc 20)
      refine ⟨selected.setPC (sitePC initial.pc 25), ?_, ?_⟩
      · simpa [probeTrace, p, active, q, event, List.append_assoc] using
          prefixRun.append ((h18.append h19).append h20)
      · simp only [if_pos rfl]
        have selectedEq : (u.setPC (sitePC initial.pc 19)).readReg64 (.gpr 20) = p := slot
        refine ⟨?_, ?_⟩
        · exact c25
        · change selected.readReg64 .x0 = p
          exact (write_same (u.setPC (sitePC initial.pc 19)) 0 _ _ (by decide)).trans selectedEq


private theorem sub_exact (a b : Address) :
    (AddWithCarry64 a (~~~b) true).1 = a - b := by
  change (1#65 + ((~~~b).zeroExtend 65 + a.zeroExtend 65)).truncate 64 = a - b
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.truncate, BitVec.zeroExtend,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_not]
  have aBound := a.isLt
  have bBound := b.isLt
  omega

private def decrementState (base : Address) (s : State) : State :=
  let counter := s.readReg64 (.gpr 21)
  (writeAt s 21 (counter - 1#64) (sitePC base 23)).setPState (AddWithCarry64 counter (~~~1#64) true).2

private theorem decrementAt {initial s : State} (entry : Entry initial) (cursor : Cursor initial 22 s) :
    Replay initial.pc (returnPC initial) s [event initial.pc 22] (decrementState initial.pc s) ∧
      Cursor initial 23 (decrementState initial.pc s) := by
  have effect : (program initial.pc).evalInst instructions[22]! s = decrementState initial.pc s := by
    change ((s.writeReg64 (.gpr 21) (AddWithCarry64 (s.readReg64 (.gpr 21)) (~~~1#64) true).1).setPState
      (AddWithCarry64 (s.readReg64 (.gpr 21)) (~~~1#64) true).2).advancePC = _
    rw [sub_exact]
    change ((s.writeReg64 (.gpr 21) (s.readReg64 (.gpr 21) - 1#64)).setPState _).setPC (s.pc + 4#64) = _
    rw [cursor.pc, site_add _ 22 23 4#64 rfl]
    rfl
  have observe_pc : observe s instructions[22]! = event initial.pc 22 :=
    congrArg (fun pc => (⟨pc, none, none⟩ : Access)) cursor.pc
  have writeFrame := core_write s 21 (s.readReg64 (.gpr 21) - 1#64) (sitePC initial.pc 23) (by decide)
  refine ⟨cursor.instruction entry effect observe_pc, rfl, cursor.live, cursor.mem, cursor.sp,
    cursor.frame.trans ?_⟩
  exact ⟨writeFrame.ambient, writeFrame.registers⟩

private theorem shift_slot (base : Address) (index : Nat) :
    slotAddress base index + 448#64 = slotAddress base (index + 1) := by
  unfold slotAddress slotSize
  rw [BitVec.add_assoc, show 448#64 = BitVec.ofNat 64 448 from rfl, ← BitVec.ofNat_add,
    Nat.add_mul]

private theorem decrement_value (remaining : Nat) :
    BitVec.ofNat 64 (remaining + 1) - 1#64 = BitVec.ofNat 64 remaining := by
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

private theorem classified_advanceScan {initial s : State} (entry : Entry initial) {index remaining : Nat}
    (bound : index + (remaining + 1) ≤ slotCount) (ready : LoopState initial s 21 index (remaining + 1)) :
    ∃ t, NodeFindClassified initial.pc (returnPC initial) s
      [event initial.pc 21, event initial.pc 22, event initial.pc 23] t ∧
      LoopState initial t (if remaining = 0 then 24 else 12) (index + 1) remaining := by
  obtain ⟨h21, c22⟩ := ready.cursor.addAt (j := 22) entry 20 20 448 (by decide) (by decide) rfl rfl
  obtain ⟨h22, c23⟩ := decrementAt entry c22
  have h21 := cursor_classify entry ready.cursor h21
  have h22 := cursor_classify entry c22 h22
  let added := writeAt s 20 (s.readReg64 (.gpr 20) + 448#64) (sitePC initial.pc 22)
  let dropped := decrementState initial.pc added
  have stored : dropped.readReg64 (.gpr 21) = BitVec.ofNat 64 remaining := by
    change (writeAt added 21 (added.readReg64 (.gpr 21) - 1#64) (sitePC initial.pc 23)).readReg64 (.gpr 21) = _
    rw [write_same _ _ _ _ (by decide)]
    change s.readReg64 (.gpr 21) - 1#64 = _
    rw [ready.count, decrement_value]
  have moved : dropped.readReg64 (.gpr 20) = slotAddress (table initial) (index + 1) := by
    change s.readReg64 (.gpr 20) + 448#64 = _
    rw [ready.slot, shift_slot]
  have zeroFlag : dropped.pstate.z = (BitVec.ofNat 64 (remaining + 1) == 1#64) := by
    change (AddWithCarry64 (s.readReg64 (.gpr 21)) (~~~1#64) true).2.z = _
    rw [Discv5.IPLAN.ARM64.cmp64_eq, ready.count]
  by_cases last : remaining = 0
  · have branch : (!dropped.pstate.z) = false := by rw [zeroFlag, last]; rfl
    obtain ⟨h23, c24⟩ := c23.neAt (j := 24) entry (-44#64) false rfl branch rfl
    have h23 := cursor_classify entry c23 h23
    exact ⟨_, (h21.append h22).append h23, by
      rw [if_pos last]
      exact ⟨c24, ready.needle, moved, stored⟩⟩
  · have diff (eq : BitVec.ofNat 64 (remaining + 1) = 1#64) : False := by
      have h := congrArg BitVec.toNat eq
      have small : remaining + 1 < 2^64 := by unfold slotCount at bound; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at h
      change remaining + 1 = 1 at h
      exact last (by omega)
    have branch : (!dropped.pstate.z) = true := by
      rw [zeroFlag, beq_eq_false_iff_ne.mpr diff]
      rfl
    obtain ⟨h23, c12⟩ := c23.neAt (j := 12) entry (-44#64) true rfl branch rfl
    have h23 := cursor_classify entry c23 h23
    exact ⟨_, (h21.append h22).append h23, by
      rw [if_neg last]
      exact ⟨c12, ready.needle, moved, stored⟩⟩

theorem classified_scan {initial : State} (callee : CheckedCompare) (entry : Entry initial) :
    ∀ remaining index s, index + (remaining + 1) ≤ slotCount →
    LoopState initial s 12 index (remaining + 1) →
    ∃ t, NodeFindClassified initial.pc (returnPC initial) s (scanTrace initial index (remaining + 1)) t ∧
      Cursor initial 25 t ∧
      t.readReg64 .x0 = addressResult initial (search (slotData initial) (request initial) index (remaining + 1)) := by
  intro remaining
  induction remaining with
  | zero =>
    intro index s bound ready
    obtain ⟨mid, first, result⟩ := classified_probe callee entry (show index < slotCount by omega) ready
    cases q : qualifies (request initial) (slotData initial index)
    · simp only [q, if_pos rfl, Bool.false_eq_true, if_false] at result
      obtain ⟨after, advance, next⟩ := classified_advanceScan entry bound result
      obtain ⟨last, exit⟩ := next.cursor.constantAt (j := 25) entry 0 0 (by decide) (by decide) rfl rfl
      have last := cursor_classify entry next.cursor last
      refine ⟨_, ?_, exit, ?_⟩
      · have path := first.append (advance.append last)
        simpa [scanTrace, q, event] using path
      · simp [search, q, addressResult, writeAt]
        rfl
    · simp only [q, if_pos rfl, Bool.false_eq_true, if_false] at result
      have step : NodeFindClassified initial.pc (returnPC initial) s (scanTrace initial index (0 + 1)) mid := by
        simpa only [scanTrace, q, if_pos rfl] using first
      exact ⟨mid, step, result.1, by simpa [search, q, addressResult] using result.2⟩
  | succ remaining ih =>
    intro index s bound ready
    obtain ⟨mid, first, result⟩ := classified_probe callee entry (show index < slotCount by omega) ready
    cases q : qualifies (request initial) (slotData initial index)
    · simp only [q, if_pos rfl, Bool.false_eq_true, if_false] at result
      obtain ⟨after, advance, next⟩ := classified_advanceScan entry bound result
      have nextReady : LoopState initial after 12 (index + 1) (remaining + 1) := by
        simpa only [show ¬remaining + 1 = 0 by omega, if_false] using next
      obtain ⟨t, last, exit, value⟩ := ih (index + 1) after (by omega) nextReady
      refine ⟨t, ?_, exit, ?_⟩
      · have path := first.append (advance.append last)
        simpa [scanTrace, q, List.append_assoc] using path
      · simpa [search, q] using value
    · simp only [q, if_pos rfl, Bool.false_eq_true, if_false] at result
      exact ⟨mid, by simpa only [scanTrace, q, if_pos rfl] using first, result.1,
        by simpa [search, q, addressResult] using result.2⟩

private theorem restore_encoding (n : Nat) (hn : n < 5) :
    instructions[(restoreSite n).val]! =
      .ldp .W64 false (saveOrder (5 - n)).1 (saveOrder (5 - n)).2
        (.Offset .sp (BitVec.ofNat 64 (16 * (5 - n)))) := by
  have options : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem restore_advance (base : Address) (n : Nat) (hn : n < 5) :
    sitePC base (restoreSite n) + 4#64 = sitePC base (restoreSite (n + 1)) := by
  apply site_add
  unfold restoreSite
  change BitVec.ofNat 64 (4 * ((25 + n)%32)) + BitVec.ofNat 64 4 =
    BitVec.ofNat 64 (4 * ((25 + (n + 1))%32))
  rw [← BitVec.ofNat_add, Nat.mod_eq_of_lt (by omega : 25 + n < 32),
    Nat.mod_eq_of_lt (by omega : 25 + (n + 1) < 32)]
  congr 1

private theorem core_pair (s : State) (r q : BitVec 5) (v w pc : Address)
    (rScratch : clobbered r = true) (qScratch : clobbered q = true) :
    CoreFrame s (((s.writeReg64 (.gpr r) v).writeReg64 (.gpr q) w).setPC pc) := by
  refine ⟨rfl, ?_⟩
  intro i keep
  have apart (k : BitVec 5) (scratch : clobbered k = true) : i ≠ k := by
    intro same
    subst i
    rw [scratch] at keep
    contradiction
  exact (write_other (s.writeReg64 (.gpr r) v) q i w pc (apart q qScratch)).trans
    (write_other s r i v pc (apart r rScratch))

private theorem restore_core {initial first : State} (n : Nat) (inside : n < 5) :
    CoreFrame (restoreBody initial first n) (restoreBody initial first (n + 1)) := by
  have pair : ∃ a b : BitVec 5, saveOrder (5 - n) = (.gpr a, .gpr b) ∧ clobbered a = true ∧ clobbered b = true := by
    have options : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases options with rfl | rfl | rfl | rfl | rfl
    · exact ⟨27, 28, rfl, rfl, rfl⟩
    · exact ⟨25, 26, rfl, rfl, rfl⟩
    · exact ⟨23, 24, rfl, rfl, rfl⟩
    · exact ⟨21, 22, rfl, rfl, rfl⟩
    · exact ⟨19, 20, rfl, rfl, rfl⟩
  obtain ⟨a, b, eq, ha, hb⟩ := pair
  rw [restoreBody, eq]
  exact core_pair _ a b _ _ _ ha hb

private theorem restore_step {initial first : State} (entry : Entry initial) (n : Nat) (hn : n < 5)
    (cursor : Cursor initial (restoreSite n) (restoreBody initial first n)) :
    Replay initial.pc (returnPC initial) (restoreBody initial first n) [restoreEvent initial n]
      (restoreBody initial first (n + 1)) ∧ Cursor initial (restoreSite (n + 1)) (restoreBody initial first (n + 1)) := by
  let s := restoreBody initial first n
  let k := 5 - n
  have sp : s.sp = (stack initial).base := cursor.sp
  have km : k ≤ 5 := by omega
  have baseAddress : s.sp + BitVec.ofNat 64 (16 * k) = slot (stack initial).base (2 * k) := by
    rw [sp, slot, show 16 * k = 8 * (2 * k) by omega]
  have firstRead : s.mem.canRead (s.sp + BitVec.ofNat 64 (16 * k)) 8 = true := by
    rw [cursor.mem, baseAddress]
    exact saved_readable entry 6 (by omega)
  have secondRead : s.mem.canRead (s.sp + BitVec.ofNat 64 (16 * k) + 8) 8 = true := by
    change s.mem.canRead (s.sp + BitVec.ofNat 64 (16 * k) + 8#64) 8 = true
    rw [cursor.mem, baseAddress, slot_second]
    exact saved_readable entry 6 (by omega)
  have aligned : s.spAligned = true :=
    sp_aligned (by rw [sp]; exact stack_aligned entry)
  have effect : (program initial.pc).evalInst instructions[(restoreSite n).val]! s =
      restoreBody initial first (n + 1) := by
    rw [restore_encoding n hn, eval_shared, load_offset _ _ _ _ _ aligned firstRead secondRead]
    unfold loadPair
    rw [cursor.mem, baseAddress]
    change ((s.writeReg64 (saveOrder k).1 ((spilled initial).read64 (slot (stack initial).base (2 * k)))).writeReg64
      (saveOrder k).2 ((spilled initial).read64 (slot (stack initial).base (2 * k) + 8#64))).advancePC = _
    rw [slot_second]
    obtain ⟨a, b⟩ := saved_pair initial 6 (by decide) (k := k) (by omega)
    change (spilled initial).read64 (slot (stack initial).base (2 * k)) = _ at a
    change (spilled initial).read64 (slot (stack initial).base (2 * k + 1)) = _ at b
    rw [a, b]
    have pc : s.pc + 4#64 = sitePC initial.pc (restoreSite (n + 1)) :=
      cursor.pc.symm ▸ restore_advance initial.pc n hn
    change ((s.writeReg64 (saveOrder k).1 (initial.readReg64 (saveOrder k).1)).writeReg64
      (saveOrder k).2 (initial.readReg64 (saveOrder k).2)).setPC (s.pc + 4#64) = _
    rw [pc]
    rfl
  have obs : observe s instructions[(restoreSite n).val]! = restoreEvent initial n := by
    rw [restore_encoding n hn]
    change (⟨s.pc, some (s.sp + BitVec.ofNat 64 (16 * k), 16), none⟩ : Access) = _
    rw [cursor.pc, baseAddress]
    rfl
  have stays (w : State) (p : Address) :
      (w.writeReg64 (saveOrder k).1 (initial.readReg64 (saveOrder k).1) |>.writeReg64 (saveOrder k).2
        (initial.readReg64 (saveOrder k).2) |>.setPC p).sp = w.sp ∧
      (w.writeReg64 (saveOrder k).1 (initial.readReg64 (saveOrder k).1) |>.writeReg64 (saveOrder k).2
        (initial.readReg64 (saveOrder k).2) |>.setPC p).mem = w.mem := by
    have options : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases options with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have stable := stays s (sitePC initial.pc (restoreSite (n + 1)))
  have frame := restore_core (initial := initial) (first := first) n hn
  exact ⟨cursor.instruction entry effect obs,
    rfl, frame.live.trans cursor.live, stable.2.trans cursor.mem, stable.1.trans cursor.sp, cursor.frame.trans frame⟩

theorem classified_popBody {initial first : State} (entry : Entry initial) (cursor : Cursor initial 25 first) (n : Nat)
    (within : n ≤ 5) :
    NodeFindClassified initial.pc (returnPC initial) first (restoreTrace initial n) (restoreBody initial first n) ∧
      Cursor initial (restoreSite n) (restoreBody initial first n) := by
  induction n with
  | zero => exact ⟨.done _, cursor⟩
  | succ n ih =>
    obtain ⟨prefixRun, next⟩ := ih (by omega)
    obtain ⟨one, last⟩ := restore_step entry n (by omega) next
    exact ⟨prefixRun.append (cursor_classify entry next one), last⟩


private theorem topPair {initial s : State} (entry : Entry initial) (cursor : Cursor initial 30 s) :
    Replay initial.pc (returnPC initial) s [⟨sitePC initial.pc 30, some ((stack initial).base, 16), none⟩]
      (returnReady initial s) := by
  have aligned : s.spAligned = true := sp_aligned (by rw [cursor.sp]; exact stack_aligned entry)
  have left : s.mem.canRead s.sp 8 = true := by
    rw [cursor.mem, cursor.sp]
    have grant := saved_readable entry 6 (k := 0) (by decide)
    change (spilled initial).canRead ((stack initial).base + 0#64) 8 = true at grant
    simpa only [BitVec.add_zero] using grant
  have right : s.mem.canRead (s.sp + 8) 8 = true := by
    rw [cursor.mem, cursor.sp]
    exact saved_readable entry 6 (k := 1) (by decide)
  have effect : (program initial.pc).evalInst instructions[30]! s = returnReady initial s := by
    change (program initial.pc).evalInst (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96)) s = _
    rw [eval_shared, load_last _ _ aligned left right]
    unfold loadPair
    have restoreSP : s.sp + 96#64 = initial.sp := by
      rw [cursor.sp]
      exact BitVec.sub_add_cancel _ _
    have pair := saved_pair initial 6 (by decide) (k := 0) (by decide)
    have a : (spilled initial).read64 (stack initial).base = initial.readReg64 (.gpr 29) := by
      have x := pair.1
      change (spilled initial).read64 ((stack initial).base + 0#64) = _ at x
      simpa only [BitVec.add_zero] using x
    have b : (spilled initial).read64 ((stack initial).base + 8#64) = returnPC initial := pair.2
    change (((s.writeReg64 .sp (s.sp + 96#64)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)).writeReg64 .lr
      (s.mem.read64 (s.sp + 8#64))).advancePC = _
    rw [restoreSP, cursor.mem, cursor.sp, a, b]
    change _ = _
    have pc := site_add initial.pc 30 31 4#64 rfl
    unfold returnReady
    exact congrArg (fun x : Address => (((s.writeReg64 .sp initial.sp).writeReg64 (.gpr 29)
      (initial.readReg64 (.gpr 29))).writeReg64 .lr (returnPC initial)).setPC x) (cursor.pc.symm ▸ pc)
  have obs : observe s instructions[30]! = ⟨sitePC initial.pc 30, some ((stack initial).base, 16), none⟩ := by
    change (⟨s.pc, some (s.sp, 16), none⟩ : Access) = _
    rw [cursor.pc, cursor.sp]
  exact cursor.instruction entry effect obs


theorem classified_finish {initial first : State} (entry : Entry initial) (cursor : Cursor initial 25 first) :
    ∃ t, NodeFindClassified initial.pc (returnPC initial) first (finishTrace initial) t ∧ Restored initial t ∧
      t.readReg64 .x0 = first.readReg64 .x0 := by
  obtain ⟨pops, c30⟩ := classified_popBody entry cursor 5 (by decide)
  let mid := restoreBody initial first 5
  let prepared := returnReady initial mid
  let t := prepared.setPC (returnPC initial)
  have c30' : Cursor initial 30 mid := c30
  have top := topPair entry c30'
  have loaded : ImageLoaded initial.pc prepared.mem := by
    have memory : prepared.mem = spilled initial := c30'.mem
    rw [memory]
    exact caller_image_after_pushes entry (by rw [saved_length]; decide)
  have lr : prepared.readReg64 .lr = returnPC initial := rfl
  have lastStep : (program initial.pc).evalInst instructions[31]! prepared = t := by
    change prepared.setPC (prepared.readReg64 .lr) = _
    rw [lr]
  have last := retire_at entry 31 loaded cursor.live rfl lastStep
  have prepFrame : CoreFrame mid prepared := by
    refine ⟨rfl, ?_⟩
    intro r keep
    have apart (k : BitVec 5) (scratch : clobbered k = true) : r ≠ k := by
      intro same
      subst r
      rw [scratch] at keep
      contradiction
    exact (write_other _ 30 r _ _ (apart 30 rfl)).trans (write_other _ 29 r _ _ (apart 29 rfl))
  refine ⟨t, pops.append ((cursor_classify entry c30' top).append (find_single_classified last 31 loaded rfl)), ⟨rfl, rfl, c30'.mem, cursor.live,
    c30'.frame.trans (prepFrame.trans (core_pc prepared _)), ?_⟩, rfl⟩
  intro i low high
  have n : i.toNat = 19 ∨ i.toNat = 20 ∨ i.toNat = 21 ∨ i.toNat = 22 ∨ i.toNat = 23 ∨
    i.toNat = 24 ∨ i.toNat = 25 ∨ i.toNat = 26 ∨ i.toNat = 27 ∨ i.toNat = 28 ∨
    i.toNat = 29 ∨ i.toNat = 30 := by omega
  rcases n with value | value | value | value | value | value | value | value | value | value | value | value
  · have eq : i = 19#5 := BitVec.eq_of_toNat_eq value
    rw [eq]
    rfl
  · have eq : i = 20#5 := BitVec.eq_of_toNat_eq value
    rw [eq]
    rfl
  · have eq : i = 21#5 := BitVec.eq_of_toNat_eq value
    rw [eq]
    rfl
  · have eq : i = 22#5 := BitVec.eq_of_toNat_eq value
    rw [eq]
    rfl
  · have eq : i = 23#5 := BitVec.eq_of_toNat_eq value
    rw [eq]
    rfl
  · have eq : i = 24#5 := BitVec.eq_of_toNat_eq value
    rw [eq]
    rfl
  · have eq : i = 25#5 := BitVec.eq_of_toNat_eq value
    rw [eq]
    rfl
  · have eq : i = 26#5 := BitVec.eq_of_toNat_eq value
    rw [eq]
    rfl
  · have eq : i = 27#5 := BitVec.eq_of_toNat_eq value
    rw [eq]
    rfl
  · have eq : i = 28#5 := BitVec.eq_of_toNat_eq value
    rw [eq]
    rfl
  · have eq : i = 29#5 := BitVec.eq_of_toNat_eq value
    rw [eq]
    rfl
  · have eq : i = 30#5 := BitVec.eq_of_toNat_eq value
    rw [eq]
    rfl

theorem classified_erase {base stop : Address} {s t : State} {events : List Access}
    (run : NodeFindClassified base stop s events t) : Replay base stop s events t := by
  induction run with
  | done => exact .done _
  | next live inside fetch _ _ ih => exact .next live inside fetch ih

theorem classified_completed {s t : State} {events : List Access}
    (entry : Entry s) (completed : Completed s t events) :
    NodeFindClassified s.pc (returnPC s) s events t := by
  obtain ⟨start,prefixRun,ready⟩ := classified_prepare entry
  have readyCount : LoopState s start 12 0 (441+1) := ready
  obtain ⟨before,body,exit,value⟩ := classified_scan _root_.ARM64.discv5_equal.equal entry 441 0 start (by decide) readyCount
  obtain ⟨final,suffix,restored,result⟩ := classified_finish entry exit
  have witness := (prefixRun.append body).append suffix
  have erased := classified_erase witness
  obtain ⟨stateEq,traceEq⟩ := completed.1.unique erased completed.2.1 restored.returnPC
  cases stateEq
  cases traceEq
  exact witness


end Discv5.NodeFind.ARM64


namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline


theorem child_loan_retires {initial : State} {base outer : Address} {s t : State} {kind : Child}
    {events : List (Observation kind)} (children : CheckedChildren)
    (ready : ChildEntry s kind) (completed : ChildCompleted s t kind events)
    (away : ∀ event ∈ events, childEventPC kind event ≠ outer)
    (loans : ∀ event ∈ events, DataLoaned initial (.child kind event)) :
    LoanRetires initial base outer events.length s t := by
  cases kind with
  | endpoint => exact endpoint_loan_retires completed.1 ((children.endpoint.effects s t events ready completed).2) away loans
  | zero => exact zero_loan_retires completed.1 ((children.zero.effects s t events ready completed).2) away loans
  | copy => exact copy_loan_retires completed.1 ((children.copy.effects s t events ready completed).2) away loans
  | find => exact find_classified_loan_retires (Discv5.NodeFind.ARM64.classified_completed ready completed) away loans
  | fits => exact fits_completed_loan_retires ready completed away loans
  | bucket => exact bucket_classified_loan_retires (Discv5.Bucket.ARM64.classified_completed ready completed) away loans
  | equal => exact equal_loan_retires completed.1 away loans
  | count => exact count_loan_retires completed.1 away loans

theorem Replay.loanRetires {initial : State} {base stop : Address} {s t : State} {events : List Event}
    (children : CheckedChildren) (run : Replay base stop s events t)
    (away : ∀ event ∈ events, eventPC event ≠ stop)
    (loans : ∀ event ∈ events, DataLoaned initial event) :
    LoanRetires initial base stop events.length s t := by
  induction run with
  | done => exact .done _
  | next i live inside pc fetched tail ih =>
    have member : instructions[i.val]! ∈ instructions := by
      have fit : i.val < instructions.length := i.isLt
      rw [getElem!_pos instructions i.val fit]
      exact List.getElem_mem fit
    have localEffect := linked_local (i:=instructions[i.val]!) (by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (member))))))))))))
    have supported := linked_supported (i:=instructions[i.val]!) (by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (member))))))))))))
    apply LoanRetires.next _ live inside fetched (loans _ (by simp)) localEffect supported
    apply ih
    · intro event member
      exact away event (by simp [member])
    · intro event member
      exact loans event (by simp [member])
  | @child s u t events kind observed site bound pc link ready native tail ih =>
    have childAway : ∀ event ∈ observed, childEventPC kind event ≠ stop := by
      intro event member
      exact away (.child kind event) (by simp [member])
    have childLoans : ∀ event ∈ observed, DataLoaned initial (.child kind event) := by
      intro event member
      exact loans (.child kind event) (by simp [member])
    have rest : LoanRetires initial base stop events.length u t := by
      apply ih
      · intro event member
        exact away event (by simp [member])
      · intro event member
        exact loans event (by simp [member])
    simpa using (child_loan_retires children ready native childAway childLoans).append rest

theorem native_prefix_data_loans {s u : State} {n : Nat}
    (entry : Entry s enr) (children : CheckedChildren)
    (segment : RetiresUntil (program s.pc) (fun st => st.pc = continuation s) n s u)
    (inside : u.pc ≠ continuation s) :
    ∃ i, (program s.pc).fetchMem u.mem u.pc = some i ∧ DataLoaned s (.caller (observe u i)) ∧
      Discv5.NodeFind.ARM64.hasLocalEffectsOnly i = true := by
  obtain ⟨t,events,complete,loans⟩ := native_complete_data_loaned entry children
  have whole := complete.1.loanRetires children (complete.1.events_away entry children) loans
  exact whole.prefix_next complete.2.1 segment inside

/-- The next actual fetched instruction has executable code and bytewise declared
loans, with read and write permissions in the current native state. -/
theorem native_prefix_loan_grants {s u : State} {n : Nat}
    (entry : Entry s enr) (children : CheckedChildren)
    (segment : RetiresUntil (program s.pc) (fun st => st.pc = continuation s) n s u)
    (inside : u.pc ≠ continuation s) :
    ∃ i, (program s.pc).fetchMem u.mem u.pc = some i ∧
      DataLoaned s (.caller (observe u i)) ∧ Discv5.NodeFind.ARM64.hasLocalEffectsOnly i = true ∧
      (∀ a width, (observe u i).read = some (a,width) → u.mem.canRead a width = true) ∧
      (∀ a width, (observe u i).write = some (a,width) → u.mem.canWrite a width = true) ∧
      u.pc.toNat % 4 = 0 ∧ u.mem.canExec u.pc 4 = true ∧
      ∃ r, r ∈ codeRegions s ∧ ∀ j<4, r.Contains (u.pc+BitVec.ofNat 64 j) := by
  obtain ⟨i,fetch,loan,localEffect⟩ := native_prefix_data_loans entry children segment inside
  obtain ⟨j,fetch',read,write⟩ := native_prefix_observed_data_grants entry children segment.native inside
  have same : i=j := Option.some.inj (fetch.symm.trans fetch')
  subst j
  have executable := native_prefix_execute_grant entry children segment.native inside
  exact ⟨i,fetch,loan,localEffect,read,write,executable.2.1,executable.2.2,
    native_prefix_code_loan_span entry children segment.native inside⟩

end Discv5.NodeAdd.ARM64
