import ImportedProofs.Discv5ARM64PeerMemory
import ImportedProofs.Discv5HashARM64.Safety

namespace Discv5.Hash.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256.ARM64 (fetch_same_cells)

private theorem WrapperOperation.interleave {ins : Instr} (op : WrapperOperation ins)
    {scope : BorrowScope} {s t : State} (cpu : CPUProjection s = CPUProjection t)
    (cells : SameCellsOn scope.protected s.mem t.mem) (access : ProtectedAccesses scope.protected ins s)
    (live : (execInstWithSvc noSyscalls ins s).status = .Running) :
    CPUProjection (execInstWithSvc noSyscalls ins s) = CPUProjection (execInstWithSvc noSyscalls ins t) ∧
    SameCellsOn scope.protected (execInstWithSvc noSyscalls ins s).mem (execInstWithSvc noSyscalls ins t).mem ∧
    GlobalTail (execInstWithSvc noSyscalls ins t) = GlobalTail t := by
  cases op with
  | permitted safe =>
    obtain ⟨regs, mem, _, _, globals⟩ :=
      permitted_projected_instruction_locality scope.protected _ safe s t cpu cells access live
    exact ⟨regs, mem, globals⟩
  | call d =>
    have project (u : State) : CPUProjection (execInstWithSvc noSyscalls (.bl d) u) =
        execInstWithSvc noSyscalls (.bl d) (CPUProjection u) := by cases u; rfl
    exact ⟨(project s).trans ((congrArg _ cpu).trans (project t).symm), cells, rfl⟩

inductive FetchedPath (program : Program) : State → List InstructionObservation → State → Prop where
  | nil (s : State) (live : s.status = .Running) : FetchedPath program s [] s
  | step {s out : State} {ins : Instr} {rest : List InstructionObservation}
      (op : WrapperOperation ins) (live : s.status = .Running)
      (fetched : program.fetchMem s.mem s.pc = some ins)
      (tail : FetchedPath program (execInstWithSvc noSyscalls ins s) rest out) :
      FetchedPath program s (instructionObservation ins s :: rest) out

theorem FetchedPath.append {p : Program} {s mid out : State}
    {one two : List InstructionObservation} (head : FetchedPath p s one mid)
    (tail : FetchedPath p mid two out) : FetchedPath p s (one ++ two) out := by
  induction head with
  | nil => exact tail
  | step allowed running fetched _ ih => exact .step allowed running fetched (ih tail)

theorem FetchedPath.live {program : Program} {s out : State}
    {seen : List InstructionObservation} (path : FetchedPath program s seen out) : s.status = .Running := by
  cases path <;> assumption

theorem FetchedPath.scheduled {program : Program} {s out : State} {seen : List InstructionObservation}
    (path : FetchedPath program s seen out) {scope : BorrowScope} (env : BorrowEnvironment scope (fun _ => True))
    (grants : ∀ e ∈ seen, CallAccess scope (observedAccessEvent e))
    (tick : Nat) (actual : State)
    (cpu : CPUProjection s = CPUProjection actual) (cells : SameCellsOn scope.protected s.mem actual.mem) :
    ∃ actualOut, ScheduledPath program env tick actual seen actualOut ∧
      CPUProjection out = CPUProjection actualOut ∧ SameCellsOn scope.protected out.mem actualOut.mem := by
  induction path generalizing tick actual with
  | nil => exact ⟨actual, .nil tick actual, cpu, cells⟩
  | @step s out ins rest op live fetched tail ih =>
    let advanced := env.advance tick actual
    have access := grants _ List.mem_cons_self
    have advancedCPU : CPUProjection s = CPUProjection advanced := cpu.trans (env.cpu tick actual).symm
    have advancedCells : SameCellsOn scope.protected s.mem advanced.mem := fun p h =>
      (cells p h).trans (env.cells tick actual trivial p h)
    have pc : advanced.pc = s.pc := (congrArg State.pc advancedCPU).symm
    have fetch : program.fetchMem advanced.mem advanced.pc = some ins := by
      apply fetch_same_cells (s := s) (t := advanced) pc fetched
      intro j
      exact (advancedCells _ (access.1 _ (.inl ⟨j.val, j.isLt, rfl⟩))).symm
    have confined : ProtectedAccesses scope.protected ins s := by
      intro a present j hj
      cases w : a.write
      · exact access.1 _ (.inr ⟨a, present, w, j, hj, rfl⟩)
      · exact .inr (access.2.1 _ ⟨a, present, w, j, hj, rfl⟩)
    obtain ⟨nextCPU, nextCells, globals⟩ := op.interleave advancedCPU advancedCells confined tail.live
    have running : advanced.status = .Running := (congrArg State.status advancedCPU).symm.trans live
    have observations := observation_of_cpu_projections ins s advanced advancedCPU nextCPU
    have safe := borrow_accesses_race_free _ _ _ access (env.accesses tick actual trivial)
    rw [observations] at safe
    have permitted : permittedInstruction ins = true ∨ ∃ delta, ins = .bl delta := by
      cases op with
      | permitted h => exact .inl h
      | call offset => exact .inr ⟨offset, rfl⟩
    have peerCells (p : Address) (outside : ¬scope.exclusive p) :
        (execInstWithSvc noSyscalls ins advanced).mem.cells p = advanced.mem.cells p := by
      apply Discv5.ARM64.ordinary_keeps_other_cells ins permitted advanced p
      rw [← observations]
      exact fun touch => outside (access.2.1 p touch)
    have permissions (p : Address) :
        (execInstWithSvc noSyscalls ins advanced).mem.perm p = advanced.mem.perm p := by
      cases op with
      | permitted h => exact permitted_preserves_permissions ins h advanced p
      | call _ => rfl
    obtain ⟨actualOut, later, regs, memory⟩ :=
      ih (fun e h => grants e (List.mem_cons_of_mem _ h)) (tick + 1) _ nextCPU nextCells
    rw [observations]
    exact ⟨actualOut, .step running fetch globals safe peerCells permissions later, regs, memory⟩

theorem ObservedSteps.fetchedPath {base : Address} {calls : CallWords} {s out : State}
    {trace : List InstructionObservation} (ran : ObservedSteps (program base calls) s trace out)
    (running : out.status = .Running) : FetchedPath (program base calls) s trace out := by
  induction ran with
  | nil => exact .nil _ running
  | @step s out ins events allowed live fetched ran ih =>
    have eq : (program base calls).evalInst ins s = execInstWithSvc noSyscalls ins s := same_evaluation ins s
    exact .step allowed live fetched (eq ▸ ih running)

private theorem copy_access_same (s : State) (op : Instr) (allowed : op ∈ Discv5.Copy.ARM64.instructions) :
    observedAccessEvent (instructionObservation op s) = copyAccessEvent (Discv5.Copy.ARM64.observe s op) := by
  open Discv5.Copy.ARM64 in
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold observedAccessEvent copyAccessEvent
    congr 1
    all_goals funext p
    all_goals
      simp [instructionObservation, observe, dataAccesses, evalAddrMode,
        Discv5.Copy.ARM64.compare, branchToBytes, loadWord, storeWord, subEight, wordBack, branchToRet, loadByte,
        storeByte, subOne, byteBack, ret, MemWidth.bytes]

private theorem copy_op (s : State) (op : Instr) :
    (Discv5.Copy.ARM64.observe s op).instruction = op := by
  unfold Discv5.Copy.ARM64.observe
  split <;> rfl

theorem copy_fetchedPath {base copy ret : Address} {calls : CallWords} {s out : State}
    {events : List Discv5.Copy.ARM64.Observation} (ran : Discv5.Copy.ARM64.Replay copy ret s events out)
    (allowed : ∀ e ∈ events, e.instruction ∈ Discv5.Copy.ARM64.instructions)
    (running : out.status = .Running) :
    ∃ trace, FetchedPath (program base calls) s trace out ∧
      trace.map observedAccessEvent = events.map copyAccessEvent := by
  induction ran with
  | done => exact ⟨[], .nil _ running, rfl⟩
  | @next s out op tail live _ fetched remainder ih =>
    have member := allowed _ List.mem_cons_self
    rw [copy_op] at member
    have permitted : permittedInstruction op = true := by
      open Discv5.Copy.ARM64 in
      simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    obtain ⟨trace, rest, traceEq⟩ := ih (fun e h => allowed e (List.mem_cons_of_mem _ h)) running
    have evaluate : (Discv5.Copy.ARM64.program copy).evalInst op s = execInstWithSvc noSyscalls op s :=
      same_evaluation op s
    have code : (program base calls).fetchMem s.mem s.pc = some op := by
      simp only [Program.fetchMem, wrapper_no_hooks]
      exact fetched
    exact ⟨_, .step (.permitted permitted) live code (evaluate ▸ rest), by
      simp only [List.map_cons, copy_access_same s op member, traceEq]⟩

end Discv5.Hash.ARM64
