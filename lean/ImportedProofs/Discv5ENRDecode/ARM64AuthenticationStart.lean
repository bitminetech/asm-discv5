import ImportedProofs.Discv5ENRDecode.ARM64PairAuthentication
import ImportedProofs.Discv5ENRDecode.ARM64DigestEntry
import ImportedProofs.Discv5ENRDecode.ARM64LinkedCrypto
import ImportedProofs.Discv5ENRDecode.ARM64DecompressTemporal

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_write)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.ARM64.Linked (LinkedExecution)
open Discv5.Imported.Secp256k1Decompress.ARM64
  (Entry SerialResult images inputTag inputX hasSerialTrace input linked output)

open Discv5.Imported.Secp256k1Decompress.ARM64 renaming stack → childStack

abbrev DecompressCallGrants (call : State) : Prop :=
  (readLimbs call.mem (call.pc + 0x1b48#64)).value =
      Discv5.Imported.Secp256k1PointAffine.inverseExponent ∧
    (∀ r, (images call.pc r).fetch (call.readReg64 .lr) = none) ∧
    ∃ (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop),
      (∀ a, known a → call.mem.isLazyFree a = false) ∧
      (∀ a, ¬ (childStack call).Contains a → ¬ (output call).Contains a → paint a = false) ∧
      Entry (call.setMem (eagerOn paint call.mem))

private theorem decompressReady {call final : State}
    {paint : BitVec 64 → Bool} {known : BitVec 64 → Prop} {events}
    (unpainted : ∀ a, ¬ (childStack call).Contains a → ¬ (output call).Contains a → paint a = false)
    (entry : Entry (call.setMem (eagerOn paint call.mem)))
    (trace : hasSerialTrace (call.setMem (eagerOn paint call.mem)) final events) :
    ReplayReady paint known (events.map observationAccesses) := by
  let staged := call.setMem (eagerOn paint call.mem)
  apply decompressSerialReady entry trace paint known
  · intro i small marked
    have inside : (input staged).Contains (staged.readReg64 .x0 + BitVec.ofNat 64 i) :=
      caller_region_contains_offset _ entry.inputGrant.valid i small
    have clear := unpainted _ (fun hs => entry.stackInput _ ⟨hs, inside⟩)
      (fun ho => entry.outputInput _ ⟨ho, inside⟩)
    rw [clear] at marked
    contradiction
  · intro i small marked
    have inside : (linked staged).Contains (staged.pc + BitVec.ofNat 64 i) :=
      caller_region_contains_offset _ entry.imageGrant.valid i small
    have clear := unpainted _ (fun hs => entry.stackCode _ ⟨hs, inside⟩)
      (fun ho => entry.outputCode _ ⟨ho, inside⟩)
    rw [clear] at marked
    contradiction

theorem runAuthenticationStart {base target encoded table out stack off wire rows returned s n}
    {imm : BitVec 26}
    (loan : PairLoan base target encoded table out stack)
    (auth : PairAuthentication base target encoded table out stack off wire rows returned s n)
    (disp : target .decompress - (base + 0x3dc) = imm.signExtend 64 <<< 2)
    (grants : s.readReg64 .x28 = 3 → DecompressCallGrants
      (decompressEntry base target (requiredKeysGate base s))) :
    (s.readReg64 .x28 ≠ 3 ∧
      Steps (program base target) s (requiredKeysGate base s) ∧
      (requiredKeysGate base s).pc = base + 0x494) ∨
    (s.readReg64 .x28 = 3 ∧
      let call := decompressEntry base target (requiredKeysGate base s)
      ∃ (events : List Crypto.ARM64.Imported.InstructionObservation) (returnedPoint : State),
        SerialResult call returnedPoint ∧
        (∀ a, returnedPoint.mem.perm a = s.mem.perm a) ∧
        (returnedPoint.readReg64 .x0 = 0 → ∀ i < 64,
          returnedPoint.mem.isLazyFree (call.readReg64 .x1 + BitVec.ofNat 64 i) = false) ∧
        events.length ≤ 236715 ∧ (∀ event ∈ events, event.pc ≠ base + 0x3e0) ∧
        Steps (program base target) s (decompressReturnGate base returnedPoint) ∧
        (program base target).CodeLoaded (decompressReturnGate base returnedPoint).mem ∧
        (decompressReturnGate base returnedPoint).pc =
          base + if returnedPoint.readReg64 .x0 = 0 then 0x3ec else 0x494) := by
  let gate := requiredKeysGate base s
  have steps := requiredKeysGate_steps auth.pc auth.running auth.memory.caller
  by_cases present : s.readReg64 .x28 = 3
  · right
    refine ⟨present, ?_⟩
    have gatePC : gate.pc = base + 0x3d0 := by simp [gate, requiredKeysGate, present]
    have write : gate.mem.canWrite (gate.readReg64 .x21 + 128#64) 8 = true := by
      change s.mem.canWrite (s.readReg64 .x21 + 128#64) 8 = true
      rw [auth.outReg]
      exact caller_region_write _ out loan.outValid auth.memory.outputWrite 128 8 (by
        have := loan.outFit
        omega)
    have apart : ∀ i < (program base target).code.length, ∀ j < 8,
        base + BitVec.ofNat 64 i ≠ gate.readReg64 .x21 + 128 + BitVec.ofNat 64 j := by
      intro i hi j hj equal
      apply loan.codeOut i hi
      change _ = s.readReg64 .x21 + 128#64 + BitVec.ofNat 64 j at equal
      rw [auth.outReg, BitVec.add_assoc, ← BitVec.ofNat_add] at equal
      rw [equal]
      exact caller_region_contains_offset _ loan.outValid _ (by have := loan.outFit; omega)
    let call := decompressEntry base target gate
    have entrySteps : Steps (program base target) gate call :=
      decompressEntry_steps gatePC auth.running auth.memory.caller disp write apart
    have callPC : call.pc = target .decompress := rfl
    have callLR : call.readReg64 .lr = base + 0x3e0 := by simp [call, decompressEntry, Reg.lr]
    have callCode : (program base target).CodeLoaded call.mem :=
      loadedAfterWordStore auth.memory.caller apart
    obtain ⟨inverse, continuation, paint, known, clean, unpainted, entry⟩ := grants present
    obtain ⟨events, point, native, linked, bound, serial, first, publication⟩ :=
      runLinkedDecompress (base := base) callPC paint known clean unpainted entry inverse
        (fun _ trace => decompressReady unpainted entry trace) continuation
    have pointCode : (program base target).CodeLoaded point.mem := linked.keeps_code callCode
    have pointPC := serial.continuation.trans callLR
    have tail := decompressReturnGate_steps pointPC serial.running pointCode
    have permissions (a : BitVec 64) : point.mem.perm a = s.mem.perm a := by
      refine (linked.keeps_permissions a).trans ?_
      change (s.mem.write64 (s.readReg64 .x21 + 128#64) (s.readReg64 .x27)).perm a = _
      rw [Discv5.Bucket.ARM64.write64_bytes]
      exact Discv5.Copy.ARM64.writeBytes_perm _ _ _ _
    refine ⟨events, point, serial, permissions, publication, bound, ?_, appendSteps steps (appendSteps entrySteps (appendSteps native tail)),
      pointCode, rfl⟩
    simpa only [callLR] using first
  · exact .inl ⟨present, steps, by change s.readReg64 .x28 ≠ 3#64 at present; simp [requiredKeysGate, present]⟩

end Discv5.ENRDecode.ARM64
