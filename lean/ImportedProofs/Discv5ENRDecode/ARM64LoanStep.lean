import ImportedProofs.Discv5ENRDecode.ARM64MemoryLoan

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Poly1305.ARM64 (local_cases extraScalar local_interleaving)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {scope : BorrowScope} {s t : State} {op : Instr}

private theorem storeForm (a : DataAccess) (member : a ∈ dataAccesses op s) (write : a.write = true) :
    (∃ size reg addr, op = .str size reg addr) ∨ ∃ w r u addr, op = .stp w r u addr := by
  cases op <;> simp only [dataAccesses, List.mem_cons, List.not_mem_nil, or_false] at member
  case str => exact .inl ⟨_, _, _, rfl⟩
  case stp => exact .inr ⟨_, _, _, _, rfl⟩
  case ldr => subst a; contradiction
  case ldp => rcases member with rfl | rfl <;> contradiction

private theorem storeProjection (basic : permittedInstruction op = true)
    (cpu : CPUProjection s = CPUProjection t)
    (paired : CPUState (replayExec op s) = CPUState (replayExec op (s.setMem t.mem))) :
    CPUProjection (replayExec op s) = CPUProjection (replayExec op t) := by
  have after : replayExec op t = CPUOverlay (replayExec op (s.setMem t.mem)) t :=
    (congrArg (replayExec op) (locality_state_of_projection s t cpu)).trans
      (permitted_global_overlay op basic (s.setMem t.mem) t)
  rw [after, locality_projection_overlay]
  simpa only [locality_projection_CPUState] using congrArg CPUProjection paired

private theorem projectBasic (basic : permittedInstruction op = true)
    (rules : ScopedPermissions scope s.mem) (loan : MemoryLoan scope s.mem t.mem)
    (cpu : CPUProjection s = CPUProjection t) (live : (replayExec op s).status = .Running) :
    CPUProjection (replayExec op s) = CPUProjection (replayExec op t) := by
  have grants := permitted_accesses_allowed op s basic live
  have actual : ∀ a ∈ dataAccesses op s, a.Allowed t.mem := fun a h => loan.allowed rules (grants a h)
  let known := fun p => scope.protected p ∧ s.mem.isLazyFree p = false
  have same : SameOctetsOn known s.mem t.mem := fun p h => (loan.initialized p h.1 h.2).2
  by_cases store : ∃ a ∈ dataAccesses op s, a.write = true
  · obtain ⟨a, member, write⟩ := store
    apply storeProjection basic cpu
    rcases storeForm a member write with ⟨z, r, addr, rfl⟩ | ⟨w, r, u, addr, rfl⟩
    · let first : DataAccess := ⟨true, (evalAddrMode s addr).1, z.bytes⟩
      have h : first ∈ dataAccesses (.str z r addr) s := List.mem_cons_self
      have guard : t.mem.canWrite first.address first.bytes = s.mem.canWrite first.address first.bytes :=
        (actual first h).trans (grants first h).symm
      exact (permission_str known z r addr s t.mem same guard).1
    · have left := locality_stp_first_member w r u addr s
      have right := locality_stp_second_member w r u addr s
      exact (permission_stp known w r u addr s t.mem same
        ((actual _ left).trans (grants _ left).symm)
        ((actual _ right).trans (grants _ right).symm)).1
  · have cover : ProtectedAccesses known op s := by
      intro a ha i hi
      have read : a.write = false := Bool.eq_false_iff.mpr (fun h => store ⟨a, ha, h⟩)
      have grant := grants a ha
      simp only [DataAccess.Allowed, read, Bool.false_eq_true, if_false, Memory.canRead,
        Bool.and_eq_true, allPerm_true_iff, allReady] at grant
      exact ⟨rules.read _ (grant.1 i hi), grant.2 i hi⟩
    exact (permitted_projected_permission_locality known op basic s t cpu same cover actual live).1

theorem MemoryLoan.project (loan : MemoryLoan scope s.mem t.mem)
    (rules : ScopedPermissions scope s.mem) (cpu : CPUProjection s = CPUProjection t)
    (ok : Operation op) (live : (replayExec op s).status = .Running) :
    CPUProjection (replayExec op s) = CPUProjection (replayExec op t) ∧
      GlobalTail (replayExec op t) = GlobalTail t := by
  cases ok with
  | localStep allowed =>
    rcases local_cases allowed with basic | extra
    · exact ⟨projectBasic basic rules loan cpu live, permitted_global_tail op basic t⟩
    · have absent : dataAccesses op s = [] := by
        cases op <;> first | rfl | exact Bool.noConfusion extra
      have hidden : ProtectedAccesses (fun _ => False) op s := by
        intro a ha
        simp [absent] at ha
      obtain ⟨paired, _, globals⟩ :=
        local_interleaving _ op allowed s t cpu (fun _ h => h.elim) hidden live
      exact ⟨paired, globals⟩
  | call d =>
    have project (q : State) : CPUProjection (replayExec (.bl d) q) =
        replayExec (.bl d) (CPUProjection q) := by cases q; rfl
    exact ⟨(project s).trans ((congrArg (replayExec (.bl d)) cpu).trans (project t).symm), rfl⟩
  | pure effect =>
    exact ⟨(effect.projects s).trans ((congrArg (replayExec op) cpu).trans (effect.projects t).symm),
      effect.keepsPlatform t⟩

theorem MemoryLoan.after (loan : MemoryLoan scope s.mem t.mem)
    (cpu : CPUProjection s = CPUProjection t) (ok : Operation op)
    (live : (replayExec op s).status = .Running)
    (pair : CPUProjection (replayExec op s) = CPUProjection (replayExec op t)) :
    MemoryLoan scope (replayExec op s).mem (replayExec op t).mem := by
  have running : (replayExec op t).status = .Running := (congrArg State.status pair).symm.trans live
  by_cases store : ∃ a ∈ dataAccesses op s, a.write = true
  · obtain ⟨a, member, write⟩ := store
    have state := locality_state_of_projection s t cpu
    have address (addr : AddrMode) : evalAddrMode t addr = evalAddrMode s addr := by
      simpa only [locality_overlay_address, locality_address_setMem] using
        congrArg (fun q => evalAddrMode q addr) state
    have reg (r : Reg) : t.readReg64 r = s.readReg64 r := by
      simpa only [locality_overlay_read64, locality_read_setMem] using
        congrArg (fun q : State => q.readReg64 r) state
    rcases storeForm a member write with ⟨z, r, addr, rfl⟩ | ⟨w, r, u, addr, rfl⟩
    · change MemoryLoan scope (execStr z r addr s).mem (execStr z r addr t).mem
      rw [execStr_memory _ _ _ _ live, execStr_memory _ _ _ _ running, address, reg]
      exact loan.writeSized _ _ _
    · change MemoryLoan scope (execStp w r u addr s).mem (execStp w r u addr t).mem
      rw [execStp_memory _ _ _ _ _ live, execStp_memory _ _ _ _ _ running]
      simp only [address, reg]
      exact (loan.writeSized _ _ _).writeSized _ _ _
  · have none (p : BitVec 64) : ¬ (observedAccessEvent (instructionObservation op s)).writes p := by
      rintro ⟨a, h, w, _⟩
      exact store ⟨a, h, w⟩
    have eq := observation_of_cpu_projections op s t cpu pair
    have self (p : BitVec 64) := scalarOutside ok s live p (none p)
    have other (p : BitVec 64) := scalarOutside ok t running p (by rw [← eq]; exact none p)
    have memEq {a b : Memory} (h : ∀ p, a.cells p = b.cells p) : a = b := by
      cases a; cases b; exact congrArg Memory.mk (funext h)
    rwa [memEq self, memEq other]

end Discv5.ENRDecode.ARM64
