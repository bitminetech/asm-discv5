import Proofs.Discv5SessionPutARM64PeerPatch
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline
set_option linter.unusedSimpArgs false

/-- Register, branch and load instructions leave the memory object unchanged. -/
theorem nonstore_memory (base : Address) (s : State) (i : Instr)
    (pure : Discv5.SessionPut.PeerSupport.PureInstruction i) :
    ((program base).evalInst i s).mem = s.mem := by
  cases i <;> simp only [Discv5.SessionPut.PeerSupport.PureInstruction] at pure <;> try contradiction
  all_goals simp only [Program.evalInst,execInstWithSvc]
  all_goals try simp only [execAddSubImm, execMoveWide, execBitfield, execLogicalShift,
    execAddSubShift, execCondSelect, execDataProc2, execDataProc3]
  all_goals repeat' split <;> simp_all [State.setMem, State.readReg, State.readReg32,
    State.readReg64, State.writeReg, State.writeReg64, State.advancePC, State.setPC, State.setPState,
    State.setStatus]
  all_goals try simp only [State.setPC,State.writeReg64,State.writeReg,State.advancePC]
  all_goals simp only [apply_ite, ite_self]
  all_goals try (repeat' split <;> rfl)

theorem load_memory (base : Address) (s : State) (w : RegWidth) (sz : MemWidth)
    (signed : Bool) (rt : Reg) (mode : AddrMode) :
    ((program base).evalInst (.ldr w sz signed rt mode) s).mem = s.mem := by
  simp only [Program.evalInst,execInstWithSvc,execLdr]
  repeat' split <;> simp_all [State.setStatus,State.setPC,State.writeReg,State.writeReg64,State.advancePC]
  all_goals simp only [apply_ite,ite_self]
  all_goals cases h : (evalAddrMode s mode).2 with
    | none => simp [h]
    | some pair => cases pair with | mk r v => cases r <;> simp [h,State.writeReg64,State.setPC,State.advancePC]

theorem pair_load_memory (base : Address) (s : State) (rt1 rt2 : Reg) (mode : AddrMode) :
    ((program base).evalInst (.ldp .W64 false rt1 rt2 mode) s).mem = s.mem := by
  simp only [Program.evalInst,execInstWithSvc,execLdp]
  repeat' split <;> simp_all [State.setStatus,State.setPC,State.writeReg,State.writeReg64,State.advancePC]
  all_goals simp only [apply_ite,ite_self]


theorem supported_nonstore_memory (base : Address) (s : State) (i : Instr)
    (supported : Discv5.SetEndpoint.ARM64.supportedInstruction i = true)
    (noWrite : (observe s i).write = none) : ((program base).evalInst i s).mem = s.mem := by
  cases i <;> simp only [Discv5.SetEndpoint.ARM64.supportedInstruction] at supported <;> try contradiction
  all_goals try exact nonstore_memory base s _ (by trivial)
  case ldr w sz signed rt mode => exact load_memory base s w sz signed rt mode
  case ldp w signed rt1 rt2 mode =>
    cases w <;> cases signed <;> simp_all [Discv5.SetEndpoint.ARM64.supportedInstruction]
    exact pair_load_memory base s rt1 rt2 mode
  case stp w rt1 rt2 mode =>
    cases w <;> simp_all [Discv5.SetEndpoint.ARM64.supportedInstruction,observe,Discv5.SessionFind.ARM64.observe,Discv5.Bucket.ARM64.observe]


/-- Parent-only, store-free replay retains the fetched image at each step. -/
theorem classify_parent_no_write {base stop : Address} {s t : State} {events : List Access}
    (run : Replay base stop s events t) (loaded : ImageLoaded base s.mem)
    (parentPC : ∀ e ∈ events, ∃ i : Site, e.pc = sitePC base i)
    (noWrite : ∀ e ∈ events, e.write = none) :
    PatchClassified base stop s events t ∧ t.mem = s.mem := by
  induction run with
  | done => exact ⟨.done _,rfl⟩
  | @next current final i tail live away fetch rest ih =>
    obtain ⟨site,pc⟩ := parentPC (observe current i) (by simp)
    have opc : (observe current i).pc = current.pc := by
      cases i <;> simp [observe,find_observe_pc]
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
    have write := noWrite (observe current (instructions[site.val]!)) (by simp)
    have frame := supported_nonstore_memory base current _ forms.1 write
    have sub := ih (frame ▸ loaded) (fun e he => parentPC e (by simp [he]))
      (fun e he => noWrite e (by simp [he]))
    exact ⟨.next live away fetch (Or.inl member) forms.1 (patch_observer_agrees _ forms.2) sub.1,sub.2.trans frame⟩


/-- The real selection path has no stores, including its bounded table scan. -/
theorem classify_selection_replay {base stop table scratch : Address} {s t : State} {events : List Access}
    (run : Replay base stop s events t) (loaded : ImageLoaded base s.mem)
    (loans : ∀ e ∈ events, SelectLoan base table scratch e) :
    PatchClassified base stop s events t ∧ t.mem = s.mem := by
  exact classify_parent_no_write run loaded (fun e h => (loans e h).1) (fun e h => (loans e h).2.1)


/-- Both linked child wrappers consume their established checked completions. -/
theorem checked_find_classified {base stop : Address} {s t : State} {trace : List Access}
    (entry : Discv5.SessionFind.ARM64.Entry s) (done : Discv5.SessionFind.ARM64.Completed s t trace)
    (outside : ¬Discv5.SessionFind.ARM64.CodeRegion s stop) :
    PatchClassified base stop s trace t :=
  find_classified_patch (Discv5.SessionFind.ARM64.classified_completed entry done)
    (find_trace_outside entry done outside)

theorem checked_copy_classified {base stop : Address} {s t : State} {trace : List Discv5.Copy.ARM64.Observation}
    (entry : Discv5.Copy.ARM64.Entry s) (done : Discv5.Copy.ARM64.Completed s t trace)
    (outside : ¬Discv5.Copy.ARM64.Within s.pc 48 stop) :
    PatchClassified base stop s (trace.map copyAccess) t := by
  have valid : ∀ e ∈ trace, e.instruction ∈ Discv5.Copy.ARM64.instructions := by
    intro e he
    exact ((ARM64.discv5_copy.equal.memorySafety _ _ _ entry done).1 e he).1
  exact copy_classified_patch done.1 (copy_trace_outside entry done outside) valid

end Discv5.SessionPut.ARM64
