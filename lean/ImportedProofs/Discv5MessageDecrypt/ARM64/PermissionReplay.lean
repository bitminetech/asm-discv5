import ImportedProofs.Discv5MessageDecrypt.ARM64.PermissionView
import ImportedProofs.Discv5MessageDecrypt.ARM64.Schedule

namespace Discv5.MessageDecrypt.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Ed25519.PublicKey.ARM64 (PermissionRefines linked_step_refines linked_keeps_permissions)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.AES128CTR.ARM64 (RegisterFrame platformReserved)

variable {Image : Type}

def idle (scope : BorrowScope) : BorrowEnvironment scope (fun _ => True) where
  advance _ s := s
  event _ _ := ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩
  cpu _ _ := rfl
  cells _ _ _ _ _ := rfl
  accesses _ _ _ := ⟨fun _ _ => id, fun _ _ => id, fun _ _ => id, fun _ _ => id⟩

theorem LinkedSchedule.idle_execution {image : Image → Program} {scope : BorrowScope} {tick : Nat}
    {s t : State} {events : List InstructionObservation}
    (ran : LinkedSchedule image (idle scope) tick s events t) (live : t.status = .Running) :
    LinkedExecution image s events t := by
  induction ran with
  | nil _ s => exact .nil s live
  | step allowed running site fetched _ _ _ ih =>
    exact .step allowed running site fetched (ih live)

private theorem keeps_permissions {op : Instr} (allowed : Operation op) (s : State) (p : BitVec 64) :
    (execute op s).mem.perm p = s.mem.perm p := by
  cases allowed with
  | localStep localOp => exact Crypto.Poly1305.ARM64.local_permissions _ localOp s p
  | call => rfl
  | pure effects => rw [effects.keepsMemory]

private theorem step_refines {scope : BorrowScope} {s t : State} {op : Instr}
    (allowed : Operation op) (live : (execute op s).status = .Running)
    (rules : ScopedPermissions scope s.mem) (cpu : CPUProjection s = CPUProjection t)
    (refines : PermissionRefines scope.protected s.mem t.mem) :
    CPUProjection (execute op s) = CPUProjection (execute op t) ∧
      PermissionRefines scope.protected (execute op s).mem (execute op t).mem ∧
      GlobalTail (execute op t) = GlobalTail t := by
  cases allowed with
  | localStep localOp =>
    have ok : Crypto.Ed25519.PublicKey.ARM64.linkedInstruction op = true := by
      simp [Crypto.Ed25519.PublicKey.ARM64.linkedInstruction, localOp]
    exact linked_step_refines ok live rules cpu refines
  | call offset =>
    have ok : Crypto.Ed25519.PublicKey.ARM64.linkedInstruction (.bl offset) = true := rfl
    exact linked_step_refines ok live rules cpu refines
  | pure effects =>
    refine ⟨?_, ?_, effects.keepsPlatform t⟩
    · rw [effects.projects, effects.projects, cpu]
    · rwa [effects.keepsMemory, effects.keepsMemory]

private theorem fetch_refines {program : Program} {scope : BorrowScope} {s t : State} {op : Instr}
    (rules : ScopedPermissions scope s.mem) (pc : t.pc = s.pc)
    (refines : PermissionRefines scope.protected s.mem t.mem)
    (fetched : program.fetchMem s.mem s.pc = some op) :
    program.fetchMem t.mem t.pc = some op := by
  have exec := fetchMem_some_canExec program s.mem s.pc op fetched
  have permit := (allPerm_true_iff s.mem (·.x) s.pc 4).mp exec
  have fetch : t.mem.canExec s.pc 4 = true := (allPerm_true_iff _ _ _ _).mpr
    (fun i h => refines.fetch _ (rules.execute _ (permit i h)) (permit i h))
  have byte (i : Nat) (fit : i < 4) := refines.octets _ (rules.execute _ (permit i fit))
  have first := byte 0 (by decide)
  simp only [BitVec.add_zero] at first
  have word : s.mem.read32 s.pc = t.mem.read32 s.pc := by
    simp only [Memory.read32, BitVec.add_zero, first, byte 1 (by decide), byte 2 (by decide), byte 3 (by decide)]
  simpa only [pc, Program.fetchMem, word, exec, fetch] using fetched

private theorem permissions_after_peer {parent child : BorrowScope} (borrows : ChildBorrow parent child)
    (env : BorrowEnvironment parent (fun _ => True)) (tick : Nat) (s : State)
    {other : Arm64.Memory} (refines : PermissionRefines child.protected other s.mem) :
    PermissionRefines child.protected other (env.advance tick s).mem := by
  have cell (p : BitVec 64) (inside : child.protected p) :=
    env.cells tick s trivial p (borrows.protects p inside)
  have perm (p : BitVec 64) (inside : child.protected p) :
      (env.advance tick s).mem.perm p = s.mem.perm p := by
    unfold Memory.perm
    rw [← cell p inside]
  refine ⟨?_, fun p h read => (perm p h).symm ▸ refines.read p h read,
    fun p h write => (perm p h).symm ▸ refines.write p h write,
    fun p h fetch => (perm p h).symm ▸ refines.fetch p h fetch, ?_⟩
  · intro p h
    exact (refines.octets p h).trans (read8_of_cell p (cell p h))
  · intro p h
    have stable := refines.materialized p h
    unfold Memory.isLazyFree at stable ⊢
    rwa [← cell p h]

/-- Replay the checked serial instructions with actual permissions, under any parent
peer schedule. The scope lift retains the same environment tick at every step. -/
theorem LinkedExecution.schedule_refined {image : Image → Program} {parent child : BorrowScope}
    {s t : State} {events : List InstructionObservation} (run : LinkedExecution image s events t)
    (loans : ChildBorrow parent child) (env : BorrowEnvironment parent (fun _ => True))
    (rules : ScopedPermissions child s.mem) (tick : Nat) (actual : State)
    (cpu : CPUProjection s = CPUProjection actual)
    (refines : PermissionRefines child.protected s.mem actual.mem) :
    ∃ actualOut, LinkedSchedule image env tick actual events actualOut ∧
      CPUProjection t = CPUProjection actualOut ∧
      PermissionRefines child.protected t.mem actualOut.mem ∧
      (∀ p, parent.protected p → ¬ child.exclusive p → actualOut.mem.cells p = actual.mem.cells p) := by
  induction run generalizing actual tick with
  | nil _ _ => exact ⟨actual, .nil tick actual, cpu, refines, fun _ _ _ => rfl⟩
  | @step s t op routine rest allowed live site fetched tail ih =>
    let advanced := env.advance tick actual
    have cpuAdvanced : CPUProjection s = CPUProjection advanced := cpu.trans (env.cpu tick actual).symm
    have before := permissions_after_peer loans env tick actual refines
    have pc : advanced.pc = s.pc := (congrArg State.pc cpuAdvanced).symm
    have running : advanced.status = .Running := (congrArg State.status cpuAdvanced).symm.trans live
    have nextFetch := fetch_refines rules pc before fetched
    obtain ⟨cpuAfter, refinAfter, globals⟩ := step_refines allowed tail.first_running rules cpuAdvanced before
    have all := (LinkedExecution.step allowed live site fetched tail).borrowed_accesses rules
    have borrowed := all (instructionObservation op s) List.mem_cons_self
    have access := loans.access borrowed
    have safe := borrow_accesses_race_free _ _ _ access (env.accesses tick actual trivial)
    have sameObservation := observation_of_cpu_projections op s advanced cpuAdvanced cpuAfter
    rw [sameObservation] at safe
    obtain ⟨actualOut, last, cpuFinal, refinFinal, frame⟩ :=
      ih (rules.transport (keeps_permissions allowed s)) (tick + 1) _ cpuAfter refinAfter
    have held (p : BitVec 64) (inside : parent.protected p) (away : ¬child.exclusive p) :
        actualOut.mem.cells p = actual.mem.cells p := by
      have written : ¬(observedAccessEvent (instructionObservation op advanced)).writes p := by
        rw [← sameObservation]
        exact fun changed => away (borrowed.2.1 p changed)
      exact (frame p inside away).trans ((operation_keeps_other_cells allowed advanced p written).trans
        (env.cells tick actual trivial p inside).symm)
    rw [sameObservation]
    exact ⟨actualOut, .step allowed running (by rwa [pc]) nextFetch globals safe last, cpuFinal, refinFinal, held⟩

theorem lift_gcm_execution {base copy gcm : BitVec 64} {calls : CallWords}
    {s t : State} {events : List InstructionObservation}
    (ran : LinkedExecution (Crypto.AES128GCMAD.ARM64.imageAt gcm) s events t) :
    LinkedExecution (imageAt base copy gcm calls) s events t := by
  induction ran with
  | nil s live => exact .nil s live
  | @step s t op routine rest allowed running site fetched _ ih =>
    exact @LinkedExecution.step Routine (imageAt base copy gcm calls) s t op (.gcm routine)
      rest allowed running site fetched ih

/-- Invoke the pinned GCM theorem on its borrowed memory view and replay the same
native instructions with the parent's actual permissions and peer schedule. -/
theorem gcm_call_refined {base copy gcm : BitVec 64} {calls : CallWords}
    {parent : BorrowScope} (call : Crypto.AES128GCMAD.ARM64.Invocation gcm)
    (borrows : ChildBorrow parent call.scope) (env : BorrowEnvironment parent (fun _ => True))
    (tick : Nat) (actual : State) (cpu : CPUProjection call.cpu = CPUProjection actual)
    (refines : PermissionRefines call.scope.protected call.cpu.mem actual.mem) :
    ∃ serial out events, LinkedSchedule (imageAt base copy gcm calls) env tick actual events out ∧
      events.length ≤ Crypto.AES128GCMAD.ARM64.budget call ∧
      (Crypto.AES128GCMAD.ARM64.Result call serial ∧ RegisterFrame platformReserved call.cpu serial) ∧
      CPUProjection serial = CPUProjection out ∧
      PermissionRefines call.scope.protected serial.mem out.mem ∧
      (∀ p, parent.protected p → ¬call.scope.exclusive p → out.mem.cells p = actual.mem.cells p) ∧
      ∀ event ∈ events, CallAccess parent (observedAccessEvent event) := by
  have verified : Crypto.AES128GCMAD.ARM64.specification.Complete :=
    Crypto.AES128GCMAD.ARM64.aes128_gcm_ad.equal.referenceAndSafety
  obtain ⟨serial, events, ran, count, result, access⟩ := verified call (idle call.scope)
  have live := result.1.abi.running
  have execution := LinkedSchedule.idle_execution ran live
  have localRun := lift_gcm_execution (base := base) (copy := copy) (calls := calls) execution
  obtain ⟨out, schedule, registers, memory, frame⟩ :=
    LinkedExecution.schedule_refined localRun borrows env call.permissions tick actual cpu refines
  exact ⟨serial, out, events, schedule, count, result, registers, memory, frame,
    fun event hit => borrows.access (access event hit _ (List.mem_singleton.mpr rfl))⟩

end Discv5.MessageDecrypt.ARM64
