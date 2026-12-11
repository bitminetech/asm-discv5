import ImportedProofs.Discv5MessageDecrypt.ARM64.OpenCall

namespace Discv5.MessageDecrypt.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked Crypto.Reference
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.AES128CTR.ARM64 (NativeReturn)
open Crypto.AES128GCMAE.ARM64 (entryCapacity)

set_option maxRecDepth 15000
set_option maxHeartbeats 4500000

/-- Keep the child end-state relation alongside the shared native trace.
These are the three real paths used by the imported OPEN timing proof. -/
private theorem child_pair_with_results {base : BitVec 64}
    (a b : Crypto.AES128GCMAD.ARM64.Invocation base) (same : Crypto.AES128GCMAD.ARM64.SamePublic a b) :
    ∃ events outA outB,
      LinkedExecution (Crypto.AES128GCMAD.ARM64.imageAt base) a.cpu events outA ∧
      LinkedExecution (Crypto.AES128GCMAD.ARM64.imageAt base) b.cpu events outB ∧
      Crypto.AES128GCMAD.ARM64.Result a outA ∧ Crypto.AES128GCMAD.ARM64.Result b outB := by
  open Crypto.AES128GCMAD.ARM64 in
  by_cases rejected : a.sealed.bytes.size < 16 ∨ (entryCapacity a.cpu).toNat < 24 + payloadCount a
  · have rejectedB : b.sealed.bytes.size < 16 ∨ (entryCapacity b.cpu).toNat < 24 + payloadCount b := by
      simpa only [payloadCount, same.sealedCount, same.capacity] using rejected
    obtain ⟨first, resultA⟩ := guard_exit_public a rejected
    obtain ⟨second, resultB⟩ := guard_exit_public b rejectedB
    rw [← entry_visit_public same, ← leave_visit_public same] at second
    exact ⟨_, _, _, first, second, resultA, resultB⟩
  have enoughA : 16 ≤ a.sealed.bytes.size := Nat.le_of_not_gt (fun short => rejected (.inl short))
  have roomA : 24 + payloadCount a ≤ (entryCapacity a.cpu).toNat := Nat.le_of_not_gt (fun small => rejected (.inr small))
  have enoughB := same.sealedCount ▸ enoughA
  have roomB : 24 + payloadCount b ≤ (entryCapacity b.cpu).toNat := by
    simpa only [payloadCount, same.sealedCount, same.capacity] using roomA
  have tags := authentication_tag_public same enoughA roomA
  by_cases matched : tagAccepted a
  · obtain ⟨_, outA, first, resultA, obsA⟩ := opened_native a enoughA roomA matched
    obtain ⟨_, outB, second, resultB, obsB⟩ := opened_native b enoughB roomB (tags.mp matched)
    rw [← obsA.same_observations same tags obsB] at second
    exact ⟨_, outA, outB, first, second, resultA, resultB⟩
  · obtain ⟨_, outA, first, resultA, obsA⟩ := wrong_native a enoughA roomA matched
    obtain ⟨_, outB, second, resultB, obsB⟩ := wrong_native b enoughB roomB (fun h => matched (tags.mpr h))
    rw [← obsA.same_observations same tags obsB, ← leave_visit_public same] at second
    exact ⟨_, outA, outB, first, second, resultA, resultB⟩

private theorem child_transport {base copy gcm : BitVec 64} {calls : CallWords}
    {s serial : State} {packet : ByteArray} {header : Header} {key : AES128Key} {capacity : Nat}
    (entry : OpenEntry gcm s packet header key capacity) {scope : BorrowScope}
    (loans : ChildBorrow scope (openScope gcm s capacity)) {events : List InstructionObservation}
    (run : LinkedExecution (Crypto.AES128GCMAD.ARM64.imageAt gcm) entry.borrowed.cpu events serial)
    (res : Crypto.AES128GCMAD.ARM64.Result entry.borrowed serial) :
    ∃ out, LinkedExecution (imageAt base copy gcm calls) s events out ∧ NativeReturn s out ∧
      out.readReg64 .x0 = BitVec.ofNat 64 (gcmAD key header.nonce (sealedList packet header)
        (associatedList header) capacity).1 ∧
      ∀ e ∈ events, CallAccess (openScope gcm s capacity) (observedAccessEvent e) := by
  have cpu : CPUProjection entry.borrowed.cpu = CPUProjection s := by
    change CPUProjection (s.setMem _) = CPUProjection s
    cases s
    rfl
  have lifted := lift_gcm_execution (base := base) (copy := copy) (calls := calls) run
  obtain ⟨out, scheduled, projection, _, _⟩ := LinkedExecution.schedule_refined lifted
    loans (idle scope) entry.borrowed.permissions 0 s cpu entry.refines
  have register (r : Reg) : out.readReg64 r = serial.readReg64 r := by
    have eq := congrArg (fun v : State => v.readReg64 r) projection.symm
    simpa only [projection_read64] using eq
  have pc := (congrArg State.pc projection).symm.trans res.abi.pc
  have sp := (congrArg State.sp projection).symm.trans res.abi.stack
  have live := (congrArg State.status projection).symm.trans res.abi.running
  exact ⟨out, LinkedSchedule.idle_execution scheduled live,
    ⟨pc, sp, live, fun i => (register _).trans (res.abi.saved i)⟩,
    (register _).trans (res.status.trans (congrArg (fun v => BitVec.ofNat 64 v.1) entry.reference)),
    lifted.borrowed_accesses entry.borrowed.permissions⟩

theorem same_open_serial {base copy gcm : BitVec 64} {calls : CallWords}
    {scopeA scopeB : BorrowScope} {s t : State} {packetA packetB : ByteArray}
    {headerA headerB : Header} {keyA keyB : AES128Key} {capacity : Nat}
    (a : OpenEntry gcm s packetA headerA keyA capacity)
    (b : OpenEntry gcm t packetB headerB keyB capacity)
    (loansA : ChildBorrow scopeA (openScope gcm s capacity))
    (loansB : ChildBorrow scopeB (openScope gcm t capacity))
    (registers : ∀ r ∈ ([Reg.x0, .x1, .x2, .x3, .x4, .lr] : List Reg), s.readReg64 r = t.readReg64 r)
    (stack : s.sp = t.sp)
    (sealedCount : (sealed packetA headerA).size = (sealed packetB headerB).size)
    (aadCount : headerA.associated.size = headerB.associated.size)
    (enoughA : 17 ≤ (sealed packetA headerA).size) (enoughB : 17 ≤ (sealed packetB headerB).size)
    (success : (openMessage packetA headerA keyA capacity).1 = 0 ↔
      (openMessage packetB headerB keyB capacity).1 = 0) :
    ∃ events outA outB,
      (LinkedExecution (imageAt base copy gcm calls) s events outA ∧ NativeReturn s outA ∧
        outA.readReg64 .x0 = BitVec.ofNat 64 (gcmAD keyA headerA.nonce
          (sealedList packetA headerA) (associatedList headerA) capacity).1 ∧
        (∀ e ∈ events, CallAccess (openScope gcm s capacity) (observedAccessEvent e))) ∧
      (LinkedExecution (imageAt base copy gcm calls) t events outB ∧ NativeReturn t outB ∧
        outB.readReg64 .x0 = BitVec.ofNat 64 (gcmAD keyB headerB.nonce
          (sealedList packetB headerB) (associatedList headerB) capacity).1 ∧
        (∀ e ∈ events, CallAccess (openScope gcm t capacity) (observedAccessEvent e))) := by
  have capacities : entryCapacity s = entryCapacity t :=
    BitVec.eq_of_toNat_eq (a.capacityField.trans b.capacityField.symm)
  have same : Crypto.AES128GCMAD.ARM64.SamePublic a.borrowed b.borrowed := by
    refine ⟨registers, stack, capacities, sealedCount, rfl, aadCount, rfl, ?_⟩
    rw [a.reference, b.reference]
    exact call_success_public a.matched b.matched enoughA enoughB success
  obtain ⟨events, _, _, runA, runB, resA, resB⟩ := child_pair_with_results a.borrowed b.borrowed same
  obtain ⟨outA, first⟩ := child_transport (base := base) (copy := copy) (calls := calls) a loansA runA resA
  obtain ⟨outB, second⟩ := child_transport (base := base) (copy := copy) (calls := calls) b loansB runB resB
  exact ⟨events, outA, outB, first, second⟩

end Discv5.MessageDecrypt.ARM64
