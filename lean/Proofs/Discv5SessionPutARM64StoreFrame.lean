import Proofs.Discv5SessionPutARM64MemoryFrame
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline
set_option linter.unusedSimpArgs false

theorem scalar_store_frame (base : Address) (s : State) (sz : MemWidth) (rt : Reg) (mode : AddrMode)
    (p : Address) (size : sz = .B8 ∨ sz = .X64)
    (away : ∀ j < sz.bytes, (evalAddrMode s mode).1 + BitVec.ofNat 64 j ≠ p) :
    ((program base).evalInst (.str sz rt mode) s).mem.cells p = s.mem.cells p := by
  have outside : (s.mem.writeSized sz (evalAddrMode s mode).1 (s.readReg64 rt)).cells p = s.mem.cells p := by
    rcases size with rfl | rfl
    · have ne : p ≠ (evalAddrMode s mode).1 := by
        have h := away 0 (by decide)
        simpa using h.symm
      simp [Memory.writeSized,Memory.write8,ne]
    · apply Discv5.Bucket.ARM64.write64_outside
      rintro ⟨j,hj,eq⟩
      exact away j hj eq.symm
  simp only [Program.evalInst,execInstWithSvc,execStr]
  repeat' split <;> simp_all [State.setStatus,State.setPC,State.writeReg64,State.advancePC,State.setMem]
  all_goals try simp only [apply_ite,ite_self]
  all_goals cases h : (evalAddrMode s mode).2 with
    | none => simp [h,outside]
    | some pair => cases pair with | mk r v => cases r <;> simp [h,State.writeReg64,State.setPC,State.advancePC,outside]

theorem pair_store_frame (base : Address) (s : State) (rt1 rt2 : Reg) (mode : AddrMode)
    (p : Address) (away : ∀ j < 16, (evalAddrMode s mode).1 + BitVec.ofNat 64 j ≠ p) :
    ((program base).evalInst (.stp .W64 rt1 rt2 mode) s).mem.cells p = s.mem.cells p := by
  let a := (evalAddrMode s mode).1
  have first : ¬Discv5.Zero.ARM64.Within a 8 p := by
    rintro ⟨j,hj,eq⟩; exact away j (by omega) eq.symm
  have second : ¬Discv5.Zero.ARM64.Within (a+8#64) 8 p := by
    rintro ⟨j,hj,eq⟩
    have eq' : a + BitVec.ofNat 64 (8+j) = p := by
      simpa [BitVec.ofNat_add,BitVec.add_assoc] using eq.symm
    exact away (8+j) (by omega) eq'
  have outside : ((s.mem.write64 a (s.readReg64 rt1)).write64 (a+8#64) (s.readReg64 rt2)).cells p = s.mem.cells p := by
    rw [Discv5.Bucket.ARM64.write64_outside _ _ _ _ second,Discv5.Bucket.ARM64.write64_outside _ _ _ _ first]
  simp only [Program.evalInst,execInstWithSvc,execStp]
  repeat' split <;> simp_all [State.setStatus,State.setPC,State.writeReg64,State.advancePC,State.setMem,Memory.writeSized]
  all_goals try simp only [apply_ite,ite_self]
  all_goals cases h : (evalAddrMode s mode).2 with
    | none => simp [h,outside,a]
    | some pair => cases pair with | mk r v => cases r <;> simp [h,State.writeReg64,State.setPC,State.advancePC,outside,a]


/-- A supported retirement preserves every byte outside its observed store. -/
theorem supported_write_frame (base : Address) (s : State) (i : Instr) (p : Address)
    (supported : Discv5.SetEndpoint.ARM64.supportedInstruction i = true)
    (observed : patchObserved i = true)
    (away : ∀ a w, (observe s i).write = some (a,w) → ∀ j < w, a+BitVec.ofNat 64 j ≠ p) :
    ((program base).evalInst i s).mem.cells p = s.mem.cells p := by
  by_cases noWrite : (observe s i).write = none
  · rw [supported_nonstore_memory base s i supported noWrite]
  · have agreement := patch_observer_agrees i observed s
    rw [agreement] at away noWrite
    cases i <;> simp only [Discv5.SetEndpoint.ARM64.supportedInstruction] at supported <;> try contradiction
    all_goals simp [Discv5.EntrySet.ARM64.observe,Discv5.Bucket.ARM64.observe] at noWrite
    case neg.str sz rt mode =>
      cases sz <;> simp only [Discv5.SetEndpoint.ARM64.supportedInstruction] at supported <;> try contradiction
      all_goals apply scalar_store_frame
      all_goals first | exact Or.inl rfl | exact Or.inr rfl | exact away _ _ rfl
    case neg.ldp w signed rt1 rt2 mode =>
      cases w <;> cases signed <;> simp_all [Discv5.EntrySet.ARM64.observe,Discv5.Bucket.ARM64.observe]
    case neg.stp w rt1 rt2 mode =>
      cases w <;> simp only [Discv5.SetEndpoint.ARM64.supportedInstruction] at supported <;> try contradiction
      apply pair_store_frame
      exact away _ _ rfl


theorem parent_step_image {base : Address} {s : State} {i : Instr}
    (loaded : ImageLoaded base s.mem)
    (supported : Discv5.SetEndpoint.ARM64.supportedInstruction i = true)
    (observed : patchObserved i = true)
    (away : ∀ site : Site, ∀ j < 4, ∀ a w, (observe s i).write = some (a,w) →
      ∀ k < w, a+BitVec.ofNat 64 k ≠ sitePC base site+BitVec.ofNat 64 j) :
    ImageLoaded base ((program base).evalInst i s).mem := by
  intro site
  obtain ⟨alignment,exec,word⟩ := loaded site
  have same : ∀ j < 4, ((program base).evalInst i s).mem.cells (sitePC base site+BitVec.ofNat 64 j) =
      s.mem.cells (sitePC base site+BitVec.ofNat 64 j) := by
    intro j hj
    exact supported_write_frame base s i _ supported observed (away site j hj)
  refine ⟨alignment,?_,?_⟩
  · simpa only [Memory.canExec,Discv5.ENREndpoint.ARM64.allPerm_same _ _ _ same] using exec
  · simpa only [Discv5.ENREndpoint.ARM64.read32_same _ same] using word

theorem classify_parent_replay {base stop : Address} {s t : State} {events : List Access}
    (run : Replay base stop s events t) (loaded : ImageLoaded base s.mem)
    (parentPC : ∀ e ∈ events, ∃ i : Site, e.pc = sitePC base i)
    (away : ∀ e ∈ events, ∀ site : Site, ∀ j < 4, ∀ a w, e.write = some (a,w) →
      ∀ k < w, a+BitVec.ofNat 64 k ≠ sitePC base site+BitVec.ofNat 64 j) :
    PatchClassified base stop s events t := by
  induction run with
  | done => exact .done _
  | @next current final i tail live outside fetch rest ih =>
    obtain ⟨site,pc⟩ := parentPC (observe current i) (by simp)
    have opc : (observe current i).pc = current.pc := by cases i <;> simp [observe,find_observe_pc]
    rw [opc] at pc
    have canonical := fetch_image loaded site
    have atSite := fetch
    rw [pc] at atSite
    have eq := Option.some.inj (atSite.symm.trans canonical)
    subst i
    have bound : site.val < instructions.length := by
      change site.val < 60
      exact site.isLt
    have member : instructions[site.val]! ∈ instructions := by
      rw [getElem!_pos instructions site.val bound]
      exact List.getElem_mem bound
    have forms := linked_patch_forms _ (Or.inl member)
    have image := parent_step_image loaded forms.1 forms.2 (away _ (by simp))
    exact .next live outside fetch (Or.inl member) forms.1 (patch_observer_agrees _ forms.2)
      (ih image (fun e he => parentPC e (by simp [he])) (fun e he => away e (by simp [he])))


theorem write_events_away {base stop : Address} {s : State} (ready : WriteReady base stop s) :
    ∀ e ∈ writeEvents base s, ∀ site : Site, ∀ j < 4, ∀ a w, e.write = some (a,w) →
      ∀ k < w, a+BitVec.ofNat 64 k ≠ sitePC base site+BitVec.ofNat 64 j := by
  intro e he site j hj a w write k hk eq
  have sep (off : Nat) (mem : off ∈ [64,72,80,88,96,104]) (n : Nat) (hn : n < 8) :
      s.readReg64 (.gpr 23)+BitVec.ofNat 64 off+BitVec.ofNat 64 n ≠ sitePC base site+BitVec.ofNat 64 j := by
    intro equal
    exact ready.separate site j hj off mem ⟨n,hn,equal.symm⟩
  simp only [writeEvents,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | he) | (rfl | rfl)
  all_goals try (simp at write)
  · obtain ⟨rfl,rfl⟩ := write
    by_cases h : k < 8
    · exact sep 72 (by simp) k h (by simpa using eq)
    · have h' := sep 80 (by simp) (k-8) (by omega)
      apply h'
      have split : k = (k-8)+8 := by omega
      rw [split,BitVec.ofNat_add] at eq
      bv_omega
  · obtain ⟨rfl,rfl⟩ := write
    by_cases h : k < 8
    · exact sep 88 (by simp) k h (by simpa using eq)
    · have h' := sep 96 (by simp) (k-8) (by omega)
      apply h'
      have split : k = (k-8)+8 := by omega
      rw [split,BitVec.ofNat_add] at eq
      bv_omega
  · obtain ⟨rfl,rfl⟩ := write
    exact sep 104 (by simp) k hk (by simpa using eq)
  · obtain ⟨rfl,rfl⟩ := write
    exact sep 64 (by simp) k hk (by simpa using eq)
  · simp only [restoreEvents,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> simp at write

theorem write_replay_classified {base stop : Address} {s t : State}
    (ready : WriteReady base stop s) (run : Replay base stop s (writeEvents base s) t) :
    PatchClassified base stop s (writeEvents base s) t :=
  classify_parent_replay run ready.loaded (write_events_code base s) (write_events_away ready)

end Discv5.SessionPut.ARM64
