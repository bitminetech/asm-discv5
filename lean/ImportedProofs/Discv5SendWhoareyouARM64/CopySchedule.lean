import ImportedProofs.Discv5SendWhoareyouARM64.ExecutableFrame

namespace Discv5.SendWhoareyou.ARM64

open Crypto.AES128CTR.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (LinkedOperation localInstruction)
open Crypto.HMACSHA256.ARM64 (fetch_same_cells)
open Discv5.Copy.ARM64 (Within Observation observe destination source size branchToBytes loadWord
  storeWord subEight wordBack branchToRet loadByte storeByte subOne byteBack ret)

private theorem copy_vocabulary {op : Instr} (supported : op ∈ Discv5.Copy.ARM64.instructions) :
    LinkedOperation op := by
  have all : Discv5.Copy.ARM64.instructions.all localInstruction = true := by decide +kernel
  exact .localStep (List.all_eq_true.mp all op supported)

private theorem copy_observes {i : Instr} (s : State) (inside : i ∈ Discv5.Copy.ARM64.instructions) (p : Address) :
    ((observedAccessEvent (instructionObservation i s)).reads p ↔
      (∃ j < 4, p = (observe s i).pc + BitVec.ofNat 64 j) ∨
        (∃ addr bytes, (observe s i).read = some (addr, bytes) ∧ ∃ j < bytes, p = addr + BitVec.ofNat 64 j)) ∧
    ((observedAccessEvent (instructionObservation i s)).writes p ↔
      ∃ addr bytes, (observe s i).write = some (addr, bytes) ∧ ∃ j < bytes, p = addr + BitVec.ofNat 64 j) := by
  simp only [Discv5.Copy.ARM64.instructions, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [observedAccessEvent, instructionObservation, observe, dataAccesses, evalAddrMode, Discv5.Copy.ARM64.compare, branchToBytes, loadWord, storeWord, subEight, wordBack, branchToRet, loadByte, storeByte, subOne, byteBack, ret]

private theorem copy_op_eval {base : Address} {i : Instr} (s : State)
    (inside : i ∈ Discv5.Copy.ARM64.instructions) :
    (Discv5.Copy.ARM64.program base).evalInst i s = execute i s := by
  simp only [Discv5.Copy.ARM64.instructions, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem observed_instruction (s : State) (op : Instr) : (observe s op).instruction = op := by
  unfold observe
  split <;> rfl

private theorem scheduled_copy_replay {base stop : Address} {s t : State} {events : List Observation}
    (ran : Discv5.Copy.ARM64.Replay base stop s events t) (endLive : t.status = .Running)
    {scope : BorrowScope} (env : BorrowEnvironment scope (fun _ => True))
    (known : ∀ e ∈ events, e.instruction ∈ Discv5.Copy.ARM64.instructions)
    (reads : ∀ e ∈ events, ∀ p, ((∃ j < 4, p = e.pc + BitVec.ofNat 64 j) ∨
      (∃ addr bytes, e.read = some (addr, bytes) ∧ ∃ j < bytes, p = addr + BitVec.ofNat 64 j)) → scope.protected p)
    (writes : ∀ e ∈ events, ∀ p,
      (∃ addr bytes, e.write = some (addr, bytes) ∧ ∃ j < bytes, p = addr + BitVec.ofNat 64 j) → scope.exclusive p)
    (tick : Nat) (actual : State) (cpu : CPUProjection s = CPUProjection actual)
    (cells : SameCellsOn scope.protected s.mem actual.mem) :
    ∃ out seen, Scheduled (Discv5.Copy.ARM64.program base) env tick actual seen out ∧
      seen.length = events.length ∧ CPUProjection t = CPUProjection out ∧
      SameCellsOn scope.protected t.mem out.mem ∧ ExecutableStable s t := by
  induction ran generalizing tick actual with
  | done _ => exact ⟨actual, [], .nil tick actual, rfl, cpu, cells, ExecutableStable.refl _⟩
  | @next s t i events live _ fetched rest ih =>
    let e := observe s i
    let advanced := env.advance tick actual
    have opcode : i ∈ Discv5.Copy.ARM64.instructions := by
      have h := known e List.mem_cons_self
      change (observe s i).instruction ∈ Discv5.Copy.ARM64.instructions at h
      simpa only [observed_instruction] using h
    have admitted := copy_vocabulary opcode
    have access : CallAccess scope (observedAccessEvent (instructionObservation i s)) :=
      ⟨fun p h => reads e List.mem_cons_self p ((copy_observes s opcode p).1.mp h),
       fun p h => writes e List.mem_cons_self p ((copy_observes s opcode p).2.mp h),
       fun _ h => h, fun _ h => h⟩
    have advancedCPU : CPUProjection s = CPUProjection advanced := cpu.trans (env.cpu tick actual).symm
    have advancedCells : SameCellsOn scope.protected s.mem advanced.mem := fun p h =>
      (cells p h).trans (env.cells tick actual trivial p h)
    have pc : advanced.pc = s.pc := (congrArg State.pc advancedCPU).symm
    have nextFetch : (Discv5.Copy.ARM64.program base).fetchMem advanced.mem advanced.pc = some i := by
      apply fetch_same_cells (s := s) (t := advanced) pc fetched
      intro j
      exact (advancedCells _ (access.1 _ (.inl ⟨j.val, j.isLt, rfl⟩))).symm
    have protect : ProtectedAccesses scope.protected i s := by
      intro a present j hj
      cases write : a.write
      · exact access.1 _ (.inr ⟨a, present, write, j, hj, rfl⟩)
      · exact .inr (access.2.1 _ ⟨a, present, write, j, hj, rfl⟩)
    have following : (execute i s).status = .Running := by
      rw [← copy_op_eval (base := base) s opcode]
      cases rest with
      | done => exact endLive
      | next h => exact h
    obtain ⟨afterCPU, afterMem, globals⟩ :=
      operation_interleaves admitted scope.protected s advanced advancedCPU advancedCells protect following
    have nextRunning : advanced.status = .Running := (congrArg State.status advancedCPU).symm.trans live
    have observations := observation_of_cpu_projections i s advanced advancedCPU afterCPU
    have safe := borrow_accesses_race_free _ _ _ access (env.accesses tick actual trivial)
    rw [observations] at safe access
    have stepStable : ExecutableStable s (execute i s) := executable_frame admitted s
    rw [← copy_op_eval (base := base) s opcode] at afterCPU afterMem stepStable
    obtain ⟨out, seen, later, count, regs, memory, exec⟩ := ih endLive
      (fun event h => known event (List.mem_cons_of_mem _ h))
      (fun event h => reads event (List.mem_cons_of_mem _ h))
      (fun event h => writes event (List.mem_cons_of_mem _ h)) (tick + 1) _ afterCPU afterMem
    exact ⟨out, _, .step admitted nextRunning nextFetch globals access safe later, congrArg (· + 1) count, regs, memory, stepStable.trans exec⟩

theorem copy_platform {s t : State} {events : List Observation}
    (entry : Discv5.Copy.ARM64.Entry s) (ran : Discv5.Copy.ARM64.Completed s t events) : RegisterFrame platformReserved s t := by
  have kept := (_root_.ARM64.discv5_copy.equal.effects s t events entry ran).1
  have vectors := congrArg State.vregs kept
  have fpsr := congrArg State.fpsr kept
  have thread := congrArg State.tpidrEl0 kept
  refine ⟨?_, vectors, fpsr, thread⟩
  intro r held
  have eq : r = 18#5 := by
    apply BitVec.eq_of_toNat_eq
    simpa [platformReserved, beq_iff_eq] using held
  subst r
  have regs := congrArg (fun st : State => st.readReg64 (.gpr 18#5)) kept
  exact regs

theorem schedule_copy {s t : State} {events : List Observation}
    (entry : Discv5.Copy.ARM64.Entry s) (ran : Discv5.Copy.ARM64.Completed s t events)
    {scope : BorrowScope} (env : BorrowEnvironment scope (fun _ => True))
    (code : ∀ p, Within s.pc 48 p → scope.protected p)
    (src : ∀ p, Within (source s) (size s) p → scope.protected p)
    (dst : ∀ p, Within (destination s) (size s) p → scope.exclusive p)
    (tick : Nat) (actual : State) (cpu : CPUProjection s = CPUProjection actual)
    (cells : SameCellsOn scope.protected s.mem actual.mem) :
    ∃ out seen, Scheduled (Discv5.Copy.ARM64.program s.pc) env tick actual seen out ∧
      seen.length = events.length ∧ CPUProjection t = CPUProjection out ∧
      SameCellsOn scope.protected t.mem out.mem ∧ ExecutableStable s t := by
  have grants := (_root_.ARM64.discv5_copy.equal.memorySafety s t events entry ran).1
  apply scheduled_copy_replay ran.1 ran.2.2 env (fun e h => (grants e h).1) _ _ tick actual cpu cells
  · intro e hit p read
    rcases read with ⟨i, hi, rfl⟩ | ⟨a, bytes, h, i, hi, rfl⟩
    · exact code _ ((grants e hit).2.1 i hi).1
    · exact src _ ((grants e hit).2.2.1 _ _ h i hi).1
  · rintro e hit p ⟨a, bytes, h, i, hi, rfl⟩
    exact dst _ ((grants e hit).2.2.2 _ _ h i hi).1

end Discv5.SendWhoareyou.ARM64
