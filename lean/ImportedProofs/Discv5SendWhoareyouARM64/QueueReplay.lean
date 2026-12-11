import ImportedProofs.Discv5SendWhoareyouARM64.QueueObservations

namespace Discv5.SendWhoareyou.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (LinkedOperation)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (fetch_same_cells)

set_option maxRecDepth 8192

theorem schedule_step {image : Program} {op : Instr} {s actual : State}
    {scope : BorrowScope} (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat)
    (admitted : LinkedOperation op) (live : s.status = .Running)
    (fetched : image.fetchMem s.mem s.pc = some op) (running : (execute op s).status = .Running)
    (access : CallAccess scope (observedAccessEvent (instructionObservation op s)))
    (cpu : CPUProjection s = CPUProjection actual) (cells : SameCellsOn scope.protected s.mem actual.mem) :
    let advanced := env.advance tick actual
    advanced.status = .Running ∧ image.fetchMem advanced.mem advanced.pc = some op ∧
      GlobalTail (execute op advanced) = GlobalTail advanced ∧
      CallAccess scope (observedAccessEvent (instructionObservation op advanced)) ∧
      ¬DataRace (observedAccessEvent (instructionObservation op advanced)) (env.event tick actual) ∧
      CPUProjection (execute op s) = CPUProjection (execute op advanced) ∧
      SameCellsOn scope.protected (execute op s).mem (execute op advanced).mem := by
  let advanced := env.advance tick actual
  have prior : CPUProjection s = CPUProjection advanced := cpu.trans (env.cpu tick actual).symm
  have same : SameCellsOn scope.protected s.mem advanced.mem := fun p h =>
    (cells p h).trans (env.cells tick actual trivial p h)
  have pc : advanced.pc = s.pc := (congrArg State.pc prior).symm
  have fetched' : image.fetchMem advanced.mem advanced.pc = some op := by
    apply fetch_same_cells (s := s) (t := advanced) pc fetched
    intro j
    exact (same _ (access.1 _ (.inl ⟨j.val, j.isLt, rfl⟩))).symm
  have protect : ProtectedAccesses scope.protected op s := by
    intro a present j hj
    cases wr : a.write
    · exact access.1 _ (.inr ⟨a, present, wr, j, hj, rfl⟩)
    · exact .inr (access.2.1 _ ⟨a, present, wr, j, hj, rfl⟩)
  obtain ⟨afterCPU, afterMem, globals⟩ := operation_interleaves admitted scope.protected s advanced prior same protect running
  have observations := observation_of_cpu_projections op s advanced prior afterCPU
  have safe := borrow_accesses_race_free _ _ _ access (env.accesses tick actual trivial)
  rw [observations] at safe access
  exact ⟨(congrArg State.status prior).symm.trans live, fetched', globals, access, safe, afterCPU, afterMem⟩

def QueueGranted (scope : BorrowScope) (e : Discv5.Bucket.ARM64.Access) : Prop :=
  (∀ j < 4, scope.protected (e.pc + BitVec.ofNat 64 j)) ∧
  (∀ a w, e.read = some (a,w) → ∀ j < w, scope.protected (a + BitVec.ofNat 64 j)) ∧
  (∀ a w, e.write = some (a,w) → ∀ j < w, scope.exclusive (a + BitVec.ofNat 64 j))

private theorem queue_exec_loaded {base : Address} {s : State}
    (loaded : Discv5.SendPacket.ARM64.ImageLoaded base s.mem) {op : Instr} (known : LinkedOperation op) :
    Discv5.SendPacket.ARM64.ImageLoaded base (execute op s).mem := by
  intro i
  obtain ⟨alignment, exec, word⟩ := loaded i
  have next := executable_word_frame known s (Discv5.Action.ARM64.sitePC base i) exec
  exact ⟨alignment, next.1, next.2.trans word⟩

private theorem observe_pc (s : State) (i : Discv5.SendPacket.ARM64.Site) :
    (Discv5.SendPacket.ARM64.observe s Discv5.SendPacket.ARM64.instructions[i.val]!).pc = s.pc := by
  fin_cases i <;> rfl

private theorem site_platform (i : Discv5.SendPacket.ARM64.Site) :
    keepsPlatform (Discv5.SendPacket.ARM64.instructions[i.val]!) = true := by
  revert i
  decide +kernel

theorem schedule_queue_body {base stop : Address} {s t : State} {events : List Discv5.Bucket.ARM64.Access}
    (ran : Discv5.SendPacket.ARM64.Replay base stop s events t) (endLive : t.status = .Running)
    (loaded : Discv5.SendPacket.ARM64.ImageLoaded base s.mem)
    {scope : BorrowScope} (env : BorrowEnvironment scope (fun _ => True))
    (granted : ∀ e ∈ events, QueueGranted scope e)
    (tick : Nat) (actual : State) (cpu : CPUProjection s = CPUProjection actual)
    (cells : SameCellsOn scope.protected s.mem actual.mem) :
    ∃ out seen, Scheduled (Discv5.SendPacket.ARM64.program base) env tick actual seen out ∧
      seen.length = events.length ∧ CPUProjection t = CPUProjection out ∧
      SameCellsOn scope.protected t.mem out.mem ∧ NativeFrame s t := by
  induction ran generalizing tick actual with
  | done => exact ⟨actual, [], .nil tick actual, rfl, cpu, cells, NativeFrame.refl _⟩
  | @next s t op events i live _ here fetched rest ih =>
    have correct := Discv5.SendPacket.ARM64.fetch_image loaded i
    rw [← here] at correct
    have opcode := Option.some.inj (fetched.symm.trans correct)
    subst op
    let op := Discv5.SendPacket.ARM64.instructions[i.val]!
    have translation := queue_eval base i s
    have admitted := queue_opcode i
    have grantedHead := granted (Discv5.SendPacket.ARM64.observe s op) List.mem_cons_self
    have access := queue_access i (by simpa only [op, observe_pc] using grantedHead.1) grantedHead.2.1 grantedHead.2.2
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
    have nextLoaded := queue_exec_loaded loaded admitted
    rw [← translation] at nextLoaded regs memory
    obtain ⟨out, seen, later, count, c, m, exec⟩ := ih endLive nextLoaded
      (fun e h => granted e (List.mem_cons_of_mem _ h)) (tick + 1) _ regs memory
    exact ⟨out, _, .step admitted awake next global grant safe later, congrArg (· + 1) count, c, m, stepStable.trans exec⟩

end Discv5.SendWhoareyou.ARM64
