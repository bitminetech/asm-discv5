import Proofs.Discv5SetEndpointARM64RaceFreedom

namespace Discv5.SetEndpoint.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access)

/-- Native instruction execution on the endpoint's linked machine program.
This records the decoded access of each retirement, including subroutines. -/
theorem AccessRetires.append {base stop : Address} {s u t : State} {xs ys : List Access}
    (first : AccessRetires base stop s xs u) (second : AccessRetires base stop u ys t) :
    AccessRetires base stop s (xs ++ ys) t := by
  induction first with
  | done => exact second
  | next away i supported live fetch _ ih => exact .next away i supported live fetch (ih second)

theorem copy_handler (base child : Address) (i : Instr)
    (valid : i ∈ Discv5.Copy.ARM64.instructions) (s : State) :
    (Discv5.Copy.ARM64.program child).evalInst i s = (program base).evalInst i s := by
  simp only [Discv5.Copy.ARM64.instructions, List.mem_cons, List.not_mem_nil, or_false] at valid
  rcases valid with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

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
    rw [copy_handler base child i valid] at rest
    have supported : supportedInstruction i = true := by
      simp only [Discv5.Copy.ARM64.instructions, List.mem_cons, List.not_mem_nil, or_false] at valid
      rcases valid with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have head := AccessRetires.next noStop i supported running fetch rest
    have eq : (⟨(Discv5.Copy.ARM64.observe s i).pc, (Discv5.Copy.ARM64.observe s i).read,
        (Discv5.Copy.ARM64.observe s i).write⟩ : Access) = Discv5.EntrySet.ARM64.observe s i := by
      simp [Discv5.Copy.ARM64.instructions] at valid
      rcases valid with h | h | h | h | h | h | h | h | h | h | h | h <;> subst i <;> rfl
    simpa [eq] using head

def entryCopyImage : Discv5.EntrySet.ARM64.Event → Prop
  | .caller _ => True
  | .copy e => e.instruction ∈ Discv5.Copy.ARM64.instructions

theorem entry_access_retires {base child stop outer : Address} {s t : State}
    {events : List Discv5.EntrySet.ARM64.Event}
    (run : Discv5.EntrySet.ARM64.Replay child stop s events t)
    (image : ∀ event ∈ events, entryCopyImage event)
    (away : ∀ event ∈ events, (entryAccess event).pc ≠ outer) :
    AccessRetires base outer s (events.map entryAccess) t := by
  induction run with
  | done => exact .done _
  | @next s t events site live inside pc fetched tail ih =>
    have fetch : (program base).fetchMem s.mem s.pc = some Discv5.EntrySet.ARM64.instructions[site.val]! := by
      simpa [program, Discv5.EntrySet.ARM64.program, Program.fetchMem, Program.externAt?,
        Program.hookAtOff?, Program.ofWords] using fetched
    have noStop := away (.caller (Discv5.EntrySet.ARM64.observe s Discv5.EntrySet.ARM64.instructions[site.val]!)) (by simp)
    have rest := ih (fun event member => image event (by simp [member]))
      (fun event member => away event (by simp [member]))
    have noStopPC : s.pc ≠ outer := by
      simp only [entryAccess, Discv5.EntrySet.ARM64.observe] at noStop
      repeat' split at noStop <;> simp_all [Discv5.Bucket.ARM64.observe]
      all_goals repeat' split at noStop <;> simp_all
    change AccessRetires base outer ((program base).evalInst _ s) _ _ at rest
    have allSites : ∀ i : Discv5.EntrySet.ARM64.Site,
        supportedInstruction Discv5.EntrySet.ARM64.instructions[i.val]! = true := by decide +kernel
    simpa [entryAccess] using (AccessRetires.next noStopPC _ (allSites site) live fetch rest)
  | @copy s u t events copied site call pc link native tail ih =>
    have copyImage : ∀ event ∈ copied, event.instruction ∈ Discv5.Copy.ARM64.instructions := by
      intro event member
      exact image (.copy event) (by simp [member])
    have copyAway : ∀ event ∈ copied, event.pc ≠ outer := by
      intro event member
      exact away (.copy event) (by simp [member])
    have rest := ih (fun event member => image event (by simp [member]))
      (fun event member => away event (by simp [member]))
    simpa [List.map_append, List.map_map, Function.comp_def, entryAccess] using
      (copy_access_retires native.1 copyImage copyAway).append rest

theorem store_handler (base child : Address) (i : Instr)
    (valid : i ∈ Discv5.StoreBE.ARM64.instructions) (s : State) :
    (Discv5.StoreBE.ARM64.program child).evalInst i s = (program base).evalInst i s := by
  simp only [Discv5.StoreBE.ARM64.instructions, List.mem_cons, List.not_mem_nil, or_false] at valid
  rcases valid with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem store_access_retires {base child outer : Address} {s t : State} {n : Nat}
    {events : List Discv5.StoreBE.ARM64.Observation}
    (run : Discv5.StoreBE.ARM64.Retires (Discv5.StoreBE.ARM64.program child) n events s t)
    (leaf : ∀ event ∈ events, event.leaf = true)
    (away : ∀ event ∈ events, event.fetch ≠ outer) :
    AccessRetires base outer s (events.map storeAccess) t := by
  induction run with
  | refl => exact .done _
  | @step s u t n events step tail ih =>
    have first := leaf (Discv5.StoreBE.ARM64.observation (Discv5.StoreBE.ARM64.program child) s) (by simp)
    have noStop : s.pc ≠ outer := by
      have h := away (Discv5.StoreBE.ARM64.observation (Discv5.StoreBE.ARM64.program child) s) (by simp)
      exact h
    have rest := ih (fun event member => leaf event (by simp [member]))
      (fun event member => away event (by simp [member]))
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
      have supported : supportedInstruction inst = true := by
        simp only [Discv5.StoreBE.ARM64.instructions, List.mem_cons, List.not_mem_nil, or_false] at valid
        rcases valid with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      have head := AccessRetires.next noStop inst supported live fetch rest
      have eq : storeAccess (Discv5.StoreBE.ARM64.observation (Discv5.StoreBE.ARM64.program child) s) =
          Discv5.EntrySet.ARM64.observe s inst := by
        simp only [storeAccess, Discv5.StoreBE.ARM64.observation, fetched, Option.bind_some]
        simp [Discv5.StoreBE.ARM64.instructions] at valid
        rcases valid with h | h | h | h | h | h | h <;> subst inst <;> rfl
      simpa [eq] using head
    | halt_unmapped live absent noExtern =>
      simp [Discv5.StoreBE.ARM64.observation, absent] at first
    | extern live hooked keep symtab =>
      have noHooks : (Discv5.StoreBE.ARM64.program child).externAt? s.pc = none := rfl
      rw [noHooks] at hooked
      contradiction
    | extern_fault live hooked broken =>
      have noHooks : (Discv5.StoreBE.ARM64.program child).externAt? s.pc = none := rfl
      rw [noHooks] at hooked
      contradiction

def eventCopyImage : Event → Prop
  | .entrySet e => entryCopyImage e
  | _ => True

def eventStoreLeaf : Event → Prop
  | .storeBE e => e.leaf = true
  | _ => True


def noSingleStore : Instr → Bool
  | .str _ _ _ => false
  | _ => true

theorem caller_access_observe (s : State) (site : Site) :
    observe s instructions[site.val]! = Discv5.EntrySet.ARM64.observe s instructions[site.val]! := by
  have allSites : ∀ i : Site, noSingleStore instructions[i.val]! = true := by decide +kernel
  have good := allSites site
  generalize heq : instructions[site.val]! = i at *
  cases i <;> simp_all [noSingleStore, observe, Discv5.EntrySet.ARM64.observe]

theorem Replay.accessRetires {base stop : Address} {s t : State} {events : List Event}
    (run : Replay base stop s events t)
    (image : ∀ event ∈ events, eventCopyImage event)
    (leaf : ∀ event ∈ events, eventStoreLeaf event)
    (away : ∀ event ∈ events, (eventAccess event).pc ≠ stop) :
    AccessRetires base stop s (events.map eventAccess) t := by
  induction run with
  | done => exact .done _
  | @next s t events site live inside pc fetched tail ih =>
    have rest := ih (fun event member => image event (by simp [member]))
      (fun event member => leaf event (by simp [member]))
      (fun event member => away event (by simp [member]))
    have allSites : ∀ i : Site, supportedInstruction instructions[i.val]! = true := by decide +kernel
    have head := AccessRetires.next inside _ (allSites site) live fetched rest
    rw [← caller_access_observe s site] at head
    exact head
  | @entrySet s u t events child site call pc link ready native tail ih =>
    have childImage : ∀ event ∈ child, entryCopyImage event := by
      intro event member
      exact image (.entrySet event) (by simp [member])
    have childAway : ∀ event ∈ child, (entryAccess event).pc ≠ stop := by
      intro event member
      exact away (.entrySet event) (by simp [member])
    have rest := ih (fun event member => image event (by simp [member]))
      (fun event member => leaf event (by simp [member]))
      (fun event member => away event (by simp [member]))
    simpa [List.map_append, List.map_map, Function.comp_def, eventAccess] using
      (entry_access_retires native.1 childImage childAway).append rest
  | @storeBE s u t events child steps pc link ready native tail ih =>
    have childLeaf : ∀ event ∈ child, event.leaf = true := by
      intro event member
      exact leaf (.storeBE event) (by simp [member])
    have childAway : ∀ event ∈ child, event.fetch ≠ stop := by
      intro event member
      exact away (.storeBE event) (by simp [member])
    have rest := ih (fun event member => image event (by simp [member]))
      (fun event member => leaf event (by simp [member]))
      (fun event member => away event (by simp [member]))
    simpa [List.map_append, List.map_map, Function.comp_def, eventAccess] using
      (store_access_retires native.retires childLeaf childAway).append rest

/-- Original grants establish that every retired instruction is a real leaf
and stays outside the endpoint return address. -/
theorem native_leaf_and_away {s t : State} {events : List Event}
    (entry : Entry s) (done : Completed s t events) :
    (∀ event ∈ events, eventStoreLeaf event) ∧
    (∀ event ∈ events, (eventAccess event).pc ≠ continuation s) := by
  have grants := all_retirements_granted entry done
  constructor
  · intro event member
    cases event with
    | caller _ => trivial
    | entrySet _ => trivial
    | storeBE e => exact (grants.2 _ member).2.2.1
  · intro event member
    have direct := grants.1 event member
    have nested := grants.2 event member
    cases event with
    | caller obs =>
      intro equal
      have inCode := direct.1 0 (by decide)
      simp only [BitVec.add_zero] at inCode
      change obs.pc = continuation s at equal
      rw [equal] at inCode
      exact entry.returnOutside (callerCode s) (by simp [textRegions]) inCode
    | entrySet e =>
      cases e with
      | caller obs =>
        intro equal
        have inCode := nested.1 0 (by decide)
        simp only [BitVec.add_zero] at inCode
        change obs.pc = continuation s at equal
        rw [equal] at inCode
        exact entry.returnOutside (entryCode s) (by simp [textRegions]) inCode
      | copy obs =>
        intro equal
        have inCode := nested.1 0 (by decide)
        simp only [BitVec.add_zero] at inCode
        change obs.pc = continuation s at equal
        rw [equal] at inCode
        exact entry.returnOutside (copyCode s) (by simp [textRegions]) inCode
    | storeBE obs =>
      intro equal
      have inCode := nested.1 0 (by decide)
      simp only [BitVec.add_zero] at inCode
      change obs.fetch = continuation s at equal
      rw [equal] at inCode
      exact entry.returnOutside (storeCode s) (by simp [textRegions]) inCode

/-- Native retirement expansion with only the nested-copy image fact left. -/
theorem native_retires_of_copy_image {s t : State} {events : List Event}
    (entry : Entry s) (done : Completed s t events)
    (image : ∀ event ∈ events, eventCopyImage event) :
    AccessRetires s.pc (continuation s) s (events.map eventAccess) t := by
  obtain ⟨leaf, away⟩ := native_leaf_and_away entry done
  exact done.1.accessRetires image leaf away

end Discv5.SetEndpoint.ARM64
