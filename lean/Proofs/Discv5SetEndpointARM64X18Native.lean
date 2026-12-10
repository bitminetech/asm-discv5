import Proofs.Discv5SetEndpointARM64X18Leaves
import Proofs.Discv5SetEndpointARM64CopyImage

namespace Discv5.SetEndpoint.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 7000
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Actual native instructions, with the platform register checked on every step. -/
inductive X18Retires (base : Address) : State → State → Prop where
  | done (s : State) : X18Retires base s s
  | next {s t : State} (i : Instr) (live : s.status = .Running)
      (fetch : (program base).fetchMem s.mem s.pc = some i)
      (keeps : ((program base).evalInst i s).readReg64 (.gpr 18) = s.readReg64 (.gpr 18))
      (tail : X18Retires base ((program base).evalInst i s) t) : X18Retires base s t

theorem X18Retires.append {base : Address} {s u t : State}
    (first : X18Retires base s u) (second : X18Retires base u t) : X18Retires base s t := by
  induction first with
  | done => exact second
  | next i live fetch keeps tail ih => exact .next i live fetch keeps (ih second)

theorem X18Retires.prefix {base stop : Address} {s t u : State} {n : Nat}
    (whole : X18Retires base s t) (atStop : t.pc = stop)
    (segment : RetiresUntil (program base) (fun st => st.pc = stop) n s u) :
    u.readReg64 (.gpr 18) = s.readReg64 (.gpr 18) := by
  induction whole generalizing n u with
  | done =>
    cases segment with
    | done => rfl
    | next away => exact (away atStop).elim
  | @next current final i live fetch keeps rest ih =>
    cases segment with
    | done => rfl
    | @next k current next u away step more =>
      cases native_step_unique base (.exec live fetch) step
      exact (ih atStop more).trans keeps

theorem copy_x18_retires {base child stop : Address} {s t : State}
    {events : List Discv5.Copy.ARM64.Observation}
    (run : Discv5.Copy.ARM64.Replay child stop s events t)
    (image : ∀ event ∈ events, event.instruction ∈ Discv5.Copy.ARM64.instructions) :
    X18Retires base s t := by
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
    have rest := ih (fun event member => image event (by simp [member]))
    rw [copy_handler base child i valid] at rest
    exact .next i running fetch (copy_inst_x18 i (program base) s valid) rest

theorem entry_x18_retires {base child stop : Address} {s t : State}
    {events : List Discv5.EntrySet.ARM64.Event}
    (run : Discv5.EntrySet.ARM64.Replay child stop s events t)
    (image : ∀ event ∈ events, entryCopyImage event) : X18Retires base s t := by
  induction run with
  | done => exact .done _
  | @next s t events site live inside pc fetched tail ih =>
    have fetch : (program base).fetchMem s.mem s.pc = some Discv5.EntrySet.ARM64.instructions[site.val]! := by
      simpa [program, Discv5.EntrySet.ARM64.program, Program.fetchMem, Program.externAt?,
        Program.hookAtOff?, Program.ofWords] using fetched
    have rest := ih (fun event member => image event (by simp [member]))
    change X18Retires base ((program base).evalInst _ s) _ at rest
    exact .next _ live fetch (entry_sites_x18 site (program base) s) rest
  | @copy s u t events copied site call pc link native tail ih =>
    have childImage : ∀ event ∈ copied, event.instruction ∈ Discv5.Copy.ARM64.instructions := by
      intro event member
      exact image (.copy event) (by simp [member])
    exact (copy_x18_retires native.1 childImage).append (ih (fun event member => image event (by simp [member])))

theorem store_x18_retires {base child : Address} {s t : State} {n : Nat}
    {events : List Discv5.StoreBE.ARM64.Observation}
    (run : Discv5.StoreBE.ARM64.Retires (Discv5.StoreBE.ARM64.program child) n events s t)
    (leaf : ∀ event ∈ events, event.leaf = true) : X18Retires base s t := by
  induction run with
  | refl => exact .done _
  | @step s u t n events step tail ih =>
    have first := leaf (Discv5.StoreBE.ARM64.observation (Discv5.StoreBE.ARM64.program child) s) (by simp)
    have rest := ih (fun event member => leaf event (by simp [member]))
    cases step with
    | @exec inst live fetched =>
      have valid : inst ∈ Discv5.StoreBE.ARM64.instructions := by
        unfold Discv5.StoreBE.ARM64.observation at first
        rw [fetched] at first
        exact List.contains_iff_mem.mp first
      have fetch : (program base).fetchMem s.mem s.pc = some inst := by
        simpa [program, Discv5.StoreBE.ARM64.program, Program.fetchMem, Program.externAt?,
          Program.hookAtOff?, Program.ofWords] using fetched
      rw [store_handler base child inst valid] at rest
      exact .next inst live fetch (store_inst_x18 inst (program base) s valid) rest
    | halt_unmapped live absent noExtern => simp [Discv5.StoreBE.ARM64.observation, absent] at first
    | extern live hooked keep symtab =>
      have noHooks : (Discv5.StoreBE.ARM64.program child).externAt? s.pc = none := rfl
      rw [noHooks] at hooked
      contradiction
    | extern_fault live hooked broken =>
      have noHooks : (Discv5.StoreBE.ARM64.program child).externAt? s.pc = none := rfl
      rw [noHooks] at hooked
      contradiction

theorem replay_x18_retires {base stop : Address} {s t : State} {events : List Event}
    (run : Replay base stop s events t)
    (image : ∀ event ∈ events, eventCopyImage event)
    (leaf : ∀ event ∈ events, eventStoreLeaf event) : X18Retires base s t := by
  induction run with
  | done => exact .done _
  | @next s t events site live inside pc fetched tail ih =>
    have rest := ih (fun event member => image event (by simp [member]))
      (fun event member => leaf event (by simp [member]))
    exact .next _ live fetched (wrapper_sites_x18 site (program base) s) rest
  | @entrySet s u t events child site call pc link ready native tail ih =>
    have childImage : ∀ event ∈ child, entryCopyImage event := by
      intro event member
      exact image (.entrySet event) (by simp [member])
    have rest := ih (fun event member => image event (by simp [member]))
      (fun event member => leaf event (by simp [member]))
    exact (entry_x18_retires native.1 childImage).append rest
  | @storeBE s u t events child steps pc link ready native tail ih =>
    have childLeaf : ∀ event ∈ child, event.leaf = true := by
      intro event member
      exact leaf (.storeBE event) (by simp [member])
    have rest := ih (fun event member => image event (by simp [member]))
      (fun event member => leaf event (by simp [member]))
    exact (store_x18_retires native.retires childLeaf).append rest

theorem completed_native_prefix_x18 {s t u : State} {events : List Event} {n : Nat}
    (entry : Entry s) (done : Completed s t events)
    (segment : RetiresUntil (program s.pc) (fun st => st.pc = continuation s) n s u) :
    u.readReg64 (.gpr 18) = s.readReg64 (.gpr 18) := by
  have leaf := (native_leaf_and_away entry done).1
  have image := completed_copy_image entry done
  have whole := replay_x18_retires done.1 image leaf
  exact whole.prefix done.2.1 segment

end Discv5.SetEndpoint.ARM64
