import ImportedProofs.Discv5SendWhoareyouARM64.QueueReplay

namespace Discv5.SendWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.Baseline
open Crypto.Poly1305.ARM64 (LinkedOperation localInstruction)
open Crypto.ChaCha20.ARM64 (execute)

private theorem action_opcode_index (i : Fin 35) :
    localInstruction (Discv5.Action.ARM64.instructions[i.val]!) = true ∨
    Discv5.Action.ARM64.instructions[i.val]! = .bl (-6416) := by
  revert i
  decide +kernel

theorem action_opcode (i : Fin 35) :
    LinkedOperation (Discv5.Action.ARM64.instructions[i.val]!) := by
  rcases action_opcode_index i with h | h
  · exact .localStep h
  · rw [h]; exact .call _

theorem action_eval (base : Address) (i : Fin 35) (s : State) :
    (Discv5.Action.ARM64.program base).evalInst (Discv5.Action.ARM64.instructions[i.val]!) s =
      execute (Discv5.Action.ARM64.instructions[i.val]!) s := by
  fin_cases i <;> rfl

private theorem action_data_span {s : State} (i : Fin 35)
    {data : DataAccess} (seen : data ∈ dataAccesses Discv5.Action.ARM64.instructions[i.val]! s)
    (j : Nat) (within : j < data.bytes) :
    ∃ address width offset, offset < width ∧
      (if data.write then (Discv5.Action.ARM64.observe s Discv5.Action.ARM64.instructions[i.val]!).write
       else (Discv5.Action.ARM64.observe s Discv5.Action.ARM64.instructions[i.val]!).read) = some (address, width) ∧
      data.address + BitVec.ofNat 64 j = address + BitVec.ofNat 64 offset := by
  fin_cases i <;>
    simp [Discv5.Action.ARM64.instructions, dataAccesses] at seen
  all_goals
    first
    | subst data
      exact ⟨_, _, j, by change j < 8 at within; omega, rfl, rfl⟩
    | rcases seen with rfl | rfl
      · exact ⟨_, _, j, by change j < 8 at within; omega, rfl, rfl⟩
      · exact ⟨_, _, 8 + j, by change j < 8 at within; omega, rfl, by rw [BitVec.ofNat_add, ← BitVec.add_assoc]; rfl⟩

theorem action_access {scope : BorrowScope} {s : State} (i : Fin 35)
    (code : ∀ j < 4, scope.protected (s.pc + BitVec.ofNat 64 j))
    (read : ∀ a w, (Discv5.Action.ARM64.observe s Discv5.Action.ARM64.instructions[i.val]!).read =
      some (a,w) → ∀ j < w, scope.protected (a + BitVec.ofNat 64 j))
    (write : ∀ a w, (Discv5.Action.ARM64.observe s Discv5.Action.ARM64.instructions[i.val]!).write =
      some (a,w) → ∀ j < w, scope.exclusive (a + BitVec.ofNat 64 j)) :
    CallAccess scope (observedAccessEvent (instructionObservation Discv5.Action.ARM64.instructions[i.val]! s)) := by
  refine ⟨?_, ?_, fun _ h => h.elim, fun _ h => h.elim⟩
  · rintro p (⟨j, within, rfl⟩ | ⟨d, seen, reading, j, within, rfl⟩)
    · exact code j within
    · obtain ⟨address, width, offset, fit, event, eq⟩ := action_data_span i seen j within
      rw [eq]
      exact read address width (by simpa only [reading, Bool.false_eq_true, ↓reduceIte] using event) offset fit
  · rintro p ⟨d, seen, writing, j, within, rfl⟩
    obtain ⟨address, width, offset, fit, event, eq⟩ := action_data_span i seen j within
    rw [eq]
    exact write address width (by simpa only [writing, ↓reduceIte] using event) offset fit

def ActionGranted (scope : BorrowScope) (e : Discv5.Action.ARM64.Access) : Prop :=
  (∀ j < 4, scope.protected (e.pc + BitVec.ofNat 64 j)) ∧
  (∀ a w, e.read = some (a,w) → ∀ j < w, scope.protected (a + BitVec.ofNat 64 j)) ∧
  (∀ a w, e.write = some (a,w) → ∀ j < w, scope.exclusive (a + BitVec.ofNat 64 j))

private theorem action_exec_loaded {base : Address} {s : State}
    (loaded : Discv5.Action.ARM64.ImageLoaded base s.mem) {op : Instr} (known : LinkedOperation op) :
    Discv5.Action.ARM64.ImageLoaded base (execute op s).mem := by
  intro i
  obtain ⟨alignment, exec, word⟩ := loaded i
  have next := executable_word_frame known s (Discv5.Action.ARM64.sitePC base i) exec
  exact ⟨alignment, next.1, next.2.trans word⟩

private theorem action_observe_pc (s : State) (i : Fin 35) :
    (Discv5.Action.ARM64.observe s Discv5.Action.ARM64.instructions[i.val]!).pc = s.pc := by
  fin_cases i <;> rfl

private theorem site_platform (i : Fin 35) :
    keepsPlatform (Discv5.Action.ARM64.instructions[i.val]!) = true := by
  revert i
  decide +kernel

theorem schedule_action_body {base stop : Address} {s t : State} {events : List Discv5.Action.ARM64.Access}
    (ran : Discv5.Action.ARM64.Replay base stop s events t) (endLive : t.status = .Running)
    (loaded : Discv5.Action.ARM64.ImageLoaded base s.mem)
    {scope : BorrowScope} (env : BorrowEnvironment scope (fun _ => True))
    (granted : ∀ e ∈ events, ActionGranted scope e)
    (tick : Nat) (actual : State) (cpu : CPUProjection s = CPUProjection actual)
    (cells : SameCellsOn scope.protected s.mem actual.mem) :
    ∃ out seen, Scheduled (Discv5.Action.ARM64.program base) env tick actual seen out ∧
      seen.length = events.length ∧ CPUProjection t = CPUProjection out ∧
      SameCellsOn scope.protected t.mem out.mem ∧ NativeFrame s t := by
  induction ran generalizing tick actual with
  | done => exact ⟨actual, [], .nil tick actual, rfl, cpu, cells, NativeFrame.refl _⟩
  | @next s t op events i live _ here fetched rest ih =>
    have correct := Discv5.Action.ARM64.image_fetch loaded i
    rw [← here] at correct
    have opcode := Option.some.inj (fetched.symm.trans correct)
    subst op
    let op := Discv5.Action.ARM64.instructions[i.val]!
    have translation := action_eval base i s
    have admitted := action_opcode i
    have grantedHead := granted (Discv5.Action.ARM64.observe s op) List.mem_cons_self
    have access := action_access i (by simpa only [op, action_observe_pc] using grantedHead.1) grantedHead.2.1 grantedHead.2.2
    have following : (execute op s).status = .Running := by
      rw [← translation]
      cases rest with
      | done => exact endLive
      | next _ awake => exact awake
    obtain ⟨awake, next, global, grant, safe, regs, memory⟩ :=
      schedule_step env tick admitted live fetched following access cpu cells
    have stepStable : NativeFrame s (execute op s) :=
      ⟨executable_frame admitted s, opcode_platform s (site_platform i)⟩
    rw [← translation] at stepStable
    have nextLoaded := action_exec_loaded loaded admitted
    rw [← translation] at nextLoaded regs memory
    obtain ⟨out, seen, later, count, c, m, exec⟩ := ih endLive nextLoaded
      (fun e h => granted e (List.mem_cons_of_mem _ h)) (tick + 1) _ regs memory
    exact ⟨out, _, .step admitted awake next global grant safe later, congrArg (· + 1) count, c, m, stepStable.trans exec⟩

end Discv5.SendWhoareyou.ARM64
