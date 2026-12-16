import ImportedProofs.Discv5PacketEncode.ARM64CipherCertified
import ImportedProofs.Discv5ARM64PeerMemory
import Proofs.SHA512Blocks.ARM64PermissionReplay

namespace Discv5.PacketEncode.ARM64

open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (EncodedByteList)
open Arm64
open Crypto.Baseline (BorrowScope Region CallAccess borrow_accesses_race_free)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Ed25519.PublicKey.ARM64 (PermissionRefines linked_step_refines linked_keeps_permissions)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.AES128CTR.ARM64 (RegisterFrame platformReserved)


set_option maxRecDepth 24000
set_option maxHeartbeats 3600000

/- The logical borrow restricts permissions only during the callee proof.
   Replay the decoded steps on the caller memory including peer writes. -/
theorem operation_keeps_other_cells {op : Instr} (allowed : Operation op) (s : State) (p : BitVec 64)
    (outside : ¬ (observedAccessEvent (instructionObservation op s)).writes p) :
    (execute op s).mem.cells p = s.mem.cells p := by
  cases allowed with
  | localStep localOp =>
    rcases Crypto.Poly1305.ARM64.local_cases localOp with ordinary | extra
    · exact Discv5.ARM64.ordinary_keeps_other_cells op (.inl ordinary) s p outside
    · cases op <;> simp only [Crypto.Poly1305.ARM64.extraScalar, Bool.false_eq_true] at extra
      all_goals simp only [execute, execInstWithSvc, execAddSubCarry, execDataProc3, execCondSelect]
      all_goals repeat' split
      all_goals simp [State.writeReg]
  | call => rfl
  | pure effects => rw [effects.keepsMemory]

theorem viewMemory_refines (scope : BorrowScope) (memory : Memory)
    (stable : ∀ p, scope.protected p → memory.isLazyFree p = false) :
    PermissionRefines scope.protected (viewMemory scope memory) memory := by
  classical
  refine ⟨fun _ _ => rfl, ?_, ?_, ?_, stable⟩
  · intro p on bit
    simpa [viewMemory_perm, viewPermission, on] using bit
  · intro p on bit
    by_cases exclusive : scope.exclusive p
    · simpa [viewMemory_perm, viewPermission, on, exclusive] using bit
    · simp [viewMemory_perm, viewPermission, on, exclusive] at bit
  · intro p on bit
    simpa [viewMemory_perm, viewPermission, on] using bit

theorem encoded_of_refines {scope : BorrowScope} {serial actual : Memory}
    {span : Region} {value : ByteList}
    (encoded : EncodedByteList serial span.base value)
    (layout : value.WellFormed) (accessible : value.size ≤ span.bytes) (valid : span.Valid)
    (held : ∀ p, span.Contains p → scope.protected p)
    (refines : PermissionRefines scope.protected serial actual) :
    EncodedByteList actual span.base value := by
  obtain ⟨header, _, offset, payload⟩ := layout
  have octet (i : Nat) (fit : i < span.bytes) :
      actual.read8 (span.base + BitVec.ofNat 64 i) = serial.read8 (span.base + BitVec.ofNat 64 i) :=
    (refines.octets _ (held _ (caller_region_contains_offset span valid i fit))).symm
  have word (i : Nat) (fit : i + 8 ≤ span.bytes) :
      actual.read64 (span.base + BitVec.ofNat 64 i) = serial.read64 (span.base + BitVec.ofNat 64 i) := by
    have plus (j : Nat) (bound : j < 8) :
        actual.read8 (span.base + BitVec.ofNat 64 i + BitVec.ofNat 64 j) =
          serial.read8 (span.base + BitVec.ofNat 64 i + BitVec.ofNat 64 j) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact octet (i + j) (by omega)
    simp only [Memory.read64, BitVec.add_zero, plus 1 (by decide),
      plus 2 (by decide), plus 3 (by decide), plus 4 (by decide), plus 5 (by decide),
      plus 6 (by decide), plus 7 (by decide)]
    have base := plus 0 (by decide)
    simp only [BitVec.add_zero] at base
    exact congrArg (fun byte => _ ++ byte) base
  have baseWord := word 0 (by omega)
  simp only [BitVec.add_zero] at baseWord
  exact ⟨baseWord.trans encoded.size, (word 8 (by omega)).trans encoded.offset,
    (word 16 (by omega)).trans encoded.count,
    fun i => (octet _ (by have := i.isLt; omega)).trans (encoded.bytes i)⟩

theorem platform_transfer {a b a' b' : State} (old : CPUProjection a = CPUProjection a')
    (next : CPUProjection b = CPUProjection b') (frame : RegisterFrame platformReserved a b) :
    RegisterFrame platformReserved a' b' := by
  have regEq (k : Reg) : b'.readReg64 k = b.readReg64 k :=
    (projection_read64 b' k).symm.trans ((congrArg (fun s : State => s.readReg64 k) next).symm.trans
      (projection_read64 b k))
  have regOld (k : Reg) : a.readReg64 k = a'.readReg64 k :=
    (projection_read64 a k).symm.trans ((congrArg (fun s : State => s.readReg64 k) old).trans
      (projection_read64 a' k))
  have vOld := congrArg State.vregs old
  have vNext := congrArg State.vregs next
  have fOld := congrArg State.fpsr old
  have fNext := congrArg State.fpsr next
  have tOld := congrArg State.tpidrEl0 old
  have tNext := congrArg State.tpidrEl0 next
  exact ⟨fun r h => (regEq _).trans ((frame.regs r h).trans (regOld _)),
    vNext.symm.trans (frame.vectors.trans vOld), fNext.symm.trans (frame.fpsr.trans fOld),
    tNext.symm.trans (frame.threadPointer.trans tOld)⟩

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

private theorem permissions_after_peer {parent child : BorrowScope} (borrows : Delegation parent child)
    (env : BorrowEnvironment parent (fun _ => True)) (tick : Nat) (s : State)
    {other : Arm64.Memory} (refines : PermissionRefines child.protected other s.mem) :
    PermissionRefines child.protected other (env.advance tick s).mem := by
  have cell (p : BitVec 64) (inside : child.protected p) :=
    env.cells tick s trivial p (borrows.read p inside)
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
    (loans : Delegation parent child) (env : BorrowEnvironment parent (fun _ => True))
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


open Crypto.AES128CTR.ARM64 (CtrSchedule CtrRoutine)

theorem ctr_execution {base : BitVec 64} {scope : BorrowScope} {tick : Nat}
    {s t : State} {events : List InstructionObservation}
    (ran : CtrSchedule base (idle scope) tick s events t) (live : t.status = .Running) :
    LinkedExecution (fun r : CtrRoutine => r.program base) s events t := by
  induction ran with
  | nil _ q => exact .nil q live
  | @step _ q out op r rest admitted running site fetched _ _ _ ih =>
    have form : Operation op := by
      cases admitted with
      | localStep good => exact .localStep good
      | call delta => exact .call delta
    exact @LinkedExecution.step CtrRoutine (fun b => b.program base) q out op r rest
      form running site fetched (ih live)

end Discv5.PacketEncode.ARM64
