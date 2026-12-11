import ImportedProofs.Discv5MessageDecrypt.ARM64.Platform
import ImportedProofs.Discv5MessageDecrypt.ARM64.OpenEntry

namespace Discv5.MessageDecrypt.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked Crypto.Reference
open Crypto.Baseline (Region BorrowScope CallAccess)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.AES128GCMAE.ARM64 (outputBuffer)
open Crypto.AES128CTR.ARM64 (NativeReturn)
open Crypto.Ed25519.PublicKey.ARM64 (PermissionRefines)

open Crypto.AES128CTR.ARM64 (RegisterFrame platformReserved)

set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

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

def outputWrites (base : BitVec 64) (sealedCount status : Nat) : Region :=
  ⟨base + 8#64, if status = 0 then 16 + (sealedCount - 16) else 0⟩

/-- The actual API writes the authenticated bytes to the full caller-granted
output and returns the child's status. The wrapper remaps 3 to 7 afterwards. -/
theorem open_child {base copy gcm : BitVec 64} {calls : CallWords} {scope : BorrowScope}
    {s : State} {packet : ByteArray} {header : Header} {key : AES128Key} {capacity : Nat}
    (entry : OpenEntry gcm s packet header key capacity)
    (loans : ChildBorrow scope (openScope gcm s capacity))
    (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat) :
    let expected := gcmAD key header.nonce (sealedList packet header) (associatedList header) capacity
    ∃ out events,
      LinkedSchedule (imageAt base copy gcm calls) env tick s events out ∧
      events.length ≤ Crypto.AES128GCMAD.ARM64.budget entry.borrowed ∧
      NativeReturn s out ∧ RegisterFrame platformReserved s out ∧ out.readReg64 .x0 = BitVec.ofNat 64 expected.1 ∧
      (∀ value, expected.2 = some value → value.WellFormed ∧ value.size ≤ capacity ∧
        EncodedByteList out.mem (outputBuffer s capacity).base value) ∧
      (∀ p, scope.protected p → ¬(openScope gcm s capacity).exclusive p → out.mem.cells p = s.mem.cells p) ∧
      (∀ event ∈ events, CallAccess scope (observedAccessEvent event)) ∧
      (∀ p, (outputBuffer s capacity).Contains p →
        ¬(outputWrites (outputBuffer s capacity).base (sealed packet header).size expected.1).Contains p →
        out.mem.read8 p = s.mem.read8 p) := by
  have cpu : CPUProjection entry.borrowed.cpu = CPUProjection s := by
    change CPUProjection (s.setMem _) = CPUProjection s
    cases s
    rfl
  obtain ⟨serial, out, events, run, length, resultWithPlatform, projection, values, frame, access⟩ :=
    gcm_call_refined (base := base) (copy := copy) (calls := calls) entry.borrowed loans env tick s cpu entry.refines
  let result := resultWithPlatform.1
  have pc := (congrArg State.pc projection).symm.trans result.abi.pc
  have sp := (congrArg State.sp projection).symm.trans result.abi.stack
  have live := (congrArg State.status projection).symm.trans result.abi.running
  have registers (r : Reg) : out.readReg64 r = serial.readReg64 r := by
    have eq := congrArg (fun v : State => v.readReg64 r) projection.symm
    simpa only [projection_read64] using eq
  have abi : NativeReturn s out :=
    ⟨pc, sp, live, fun i => (registers _).trans (result.abi.saved i)⟩
  refine ⟨out, events, run, length, abi, platform_transfer cpu projection resultWithPlatform.2, ?_, ?_, frame, access, ?_⟩
  · rw [registers, result.status, entry.reference]
  · intro value released
    have serialReleased : entry.borrowed.reference.2 = some value := by rwa [entry.reference]
    obtain ⟨layout, fits, output⟩ := result.output value serialReleased
    have held (p : BitVec 64) (h : (outputBuffer s capacity).Contains p) :
        entry.borrowed.scope.protected p := .inr (.inr h)
    exact ⟨layout, fits, encoded_of_refines output layout fits entry.outputAccess.valid held values⟩

  · intro p inside untouched
    have owned : entry.borrowed.scope.protected p := .inr (.inr inside)
    have outsideStack : ¬(Crypto.AES128GCMAE.ARM64.callStack entry.borrowed.cpu).Contains p :=
      fun h => entry.stackOutput p ⟨h, inside⟩
    have outsideWrites : ¬entry.borrowed.written.Contains p := by
      unfold Crypto.AES128GCMAD.ARM64.Invocation.written
      rw [entry.reference]
      exact untouched
    have preserved := result.frame p owned outsideStack outsideWrites
    have byteEq : serial.mem.read8 p = entry.borrowed.cpu.mem.read8 p := by
      simp [Memory.read8, preserved]
    exact (values.octets p owned).symm.trans (byteEq.trans (entry.refines.octets p owned))

/-- Public wrapper inputs determine only the child's geometry and the
externally visible success outcome. Neither key nor ciphertext bytes enter
the observation relation. -/
theorem open_child_public {base copy gcm : BitVec 64} {calls : CallWords}
    {scopeA scopeB : BorrowScope} {s t : State} {packetA packetB : ByteArray}
    {headerA headerB : Header} {keyA keyB : AES128Key} {capacityA capacityB : Nat}
    (a : OpenEntry gcm s packetA headerA keyA capacityA)
    (b : OpenEntry gcm t packetB headerB keyB capacityB)
    (loansA : ChildBorrow scopeA (openScope gcm s capacityA))
    (loansB : ChildBorrow scopeB (openScope gcm t capacityB))
    (envA : BorrowEnvironment scopeA (fun _ => True)) (envB : BorrowEnvironment scopeB (fun _ => True))
    (tick : Nat)
    (registers : ∀ r ∈ ([Reg.x0, .x1, .x2, .x3, .x4, .lr] : List Reg), s.readReg64 r = t.readReg64 r)
    (stack : s.sp = t.sp)
    (capacity : capacityA = capacityB)
    (sealedCount : (sealed packetA headerA).size = (sealed packetB headerB).size)
    (aadCount : headerA.associated.size = headerB.associated.size)
    (enoughA : 17 ≤ (sealed packetA headerA).size) (enoughB : 17 ≤ (sealed packetB headerB).size)
    (success : (openMessage packetA headerA keyA capacityA).1 = 0 ↔
      (openMessage packetB headerB keyB capacityB).1 = 0) :
    ∃ events outA outB,
      LinkedSchedule (imageAt base copy gcm calls) envA tick s events outA ∧
      LinkedSchedule (imageAt base copy gcm calls) envB tick t events outB := by
  have capacities : Crypto.AES128GCMAE.ARM64.entryCapacity s = Crypto.AES128GCMAE.ARM64.entryCapacity t :=
    BitVec.eq_of_toNat_eq (a.capacityField.trans (capacity.trans b.capacityField.symm))
  have same : Crypto.AES128GCMAD.ARM64.SamePublic a.borrowed b.borrowed := by
    refine ⟨registers, stack, capacities, sealedCount, rfl, aadCount, rfl, ?_⟩
    rw [a.reference, b.reference]
    exact call_success_public a.matched b.matched enoughA enoughB success
  obtain ⟨events, serialA, serialB, runA, runB⟩ :=
    Crypto.AES128GCMAD.ARM64.native_pair a.borrowed b.borrowed same
  have cpuA : CPUProjection a.borrowed.cpu = CPUProjection s := by
    change CPUProjection (s.setMem _) = CPUProjection s
    cases s
    rfl
  have cpuB : CPUProjection b.borrowed.cpu = CPUProjection t := by
    change CPUProjection (t.setMem _) = CPUProjection t
    cases t
    rfl
  obtain ⟨outA, ranA, _, _, _⟩ := LinkedExecution.schedule_refined
    (lift_gcm_execution (base := base) (copy := copy) (calls := calls) runA)
    loansA envA a.borrowed.permissions tick s cpuA a.refines
  obtain ⟨outB, ranB, _, _, _⟩ := LinkedExecution.schedule_refined
    (lift_gcm_execution (base := base) (copy := copy) (calls := calls) runB)
    loansB envB b.borrowed.permissions tick t cpuB b.refines
  exact ⟨events, outA, outB, ranA, ranB⟩

end Discv5.MessageDecrypt.ARM64
