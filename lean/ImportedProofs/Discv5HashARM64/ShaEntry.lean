import ImportedProofs.Discv5HashARM64.KeccakEntry
import ImportedProofs.Discv5ARM64SHA256Call

namespace Discv5.Hash.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Discv5.ARM64.SHA256 (modelAuthority)

structure ShaResources (base : Address) (s : State) : Prop where
  stackRead : ∀ p, (stackOwned s).Contains p → s.mem.canRead p 1 = true
  digestValid : (digestRegion s).Valid
  digestAligned : (digestAddress s).toNat % 8 = 0
  digestSeparate : (digestRegion s).Disjoint (stackOwned s)
  digestImage : (digestRegion s).Disjoint (callerImage base)
  digestWrite : ∀ p, (digestRegion s).Contains p → s.mem.canWrite p 1 = true
  imageValid : (callerImage base).Valid
  imageSeparate : (callerImage base).Disjoint (stackOwned s)
  loaded : (Crypto.ARM64.Imported.program base).CodeLoaded s.mem

theorem sha_call_frame {s copied : State} {sha keccak : Address}
    (args : CopyReturn s copied) :
    entryStack (digestChild s copied sha keccak) = s.sp - BitVec.ofNat 64 848 := by
  unfold entryStack
  rw [(digest_child_registers args sha keccak).2.1]
  change (s.sp - 432#64) - 416#64 = _
  rw [BitVec.sub_sub]
  rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
theorem sha_entry {base target sha keccak : Address} {calls : CallWords} {s copied : State}
    {events : List Discv5.Copy.ARM64.Observation}
    (entry : RawCopyEntry base target calls s)
    (resources : ShaResources sha s)
    (done : Discv5.Copy.ARM64.Completed (copyState s target) copied events)
    (selected : selector s = 0#64) :
    let child := digestChild s copied sha keccak
    PermissionViewInputs sha child (message s) 328 (modelAuthority child.mem) ∧
      (Crypto.ARM64.Imported.program sha).CodeLoaded child.mem := by
  let child := digestChild s copied sha keccak
  have args := copy_return_registers entry done
  obtain ⟨pc, sp, x0, x1, mem, status⟩ := digest_child_registers args sha keccak
  have stackBase := sha_call_frame (sha := sha) (keccak := keccak) args
  have inputShape : callerInput child 328 = localRegion s := by
    change (⟨(digestChild s copied sha keccak).readReg64 .x0, 328⟩ : Region) = _
    rw [x0]
    rfl
  have outputShape : callerOutput child = digestRegion s := by
    change (⟨(digestChild s copied sha keccak).readReg64 .x1, 32⟩ : Region) = _
    rw [x1]
    rfl
  have frameShape : callerStack child = ⟨s.sp - BitVec.ofNat 64 848, 416⟩ := by
    unfold callerStack
    rw [show entryStack child = _ from stackBase]
  have ⟨inputValid, inputOwned⟩ := stack_spot entry.stack 432 328 (by decide) (by decide)
  have ⟨frameValid, frameOwned⟩ := stack_spot entry.stack 848 416 (by decide) (by decide)
  have inputRead (p : Address) (within : (localRegion s).Contains p) : child.mem.canRead p 1 = true := by
    change (digestChild s copied sha keccak).mem.canRead p 1 = true
    rw [mem]
    exact after_copy_readable entry done (resources.stackRead p (inputOwned p within))
  have loaded : (Crypto.ARM64.Imported.program sha).CodeLoaded child.mem := by
    apply native_image_preserved resources.loaded
    intro i fit
    change i < 896 at fit
    change (digestChild s copied sha keccak).mem.cells _ = _
    rw [mem]
    apply copy_exterior entry done
    exact fun h => resources.imageSeparate _ ⟨caller_region_contains_offset _ resources.imageValid i fit, h⟩
  obtain ⟨codeAligned, _, code⟩ := codeLoaded_iff.mp loaded
  have codePerm (p : Address) (inside : (callerImage sha).Contains p) :
      child.mem.perm p = some Perm.rx ∧ child.mem.isLazyFree p = false := by
    let i := (p - sha).toNat
    have fit : i < (Crypto.ARM64.Imported.program sha).code.length := by
      change i < 896
      change sha.toNat ≤ p.toNat ∧ p.toNat < sha.toNat + 896 at inside
      change (p - sha).toNat < 896
      rw [BitVec.toNat_sub_of_le inside.1]
      omega
    have address : sha + BitVec.ofNat 64 i = p := address_reconstruct _ _
    simpa only [show (Crypto.ARM64.Imported.program sha).base = sha from rfl, address] using (code i fit).2
  have messageCount : (message s).bytes.size = count s := by simp [message, stackInput, input, count]
  have fits := entry.limit
  change count s ≤ 304 at fits
  have encoding : Crypto.HMACSHA256.EncodedByteList child.mem (child.readReg64 .x0) (message s) := by
    change Crypto.HMACSHA256.EncodedByteList (digestChild s copied sha keccak).mem
      ((digestChild s copied sha keccak).readReg64 .x0) (message s)
    rw [mem, x0]
    exact encoded_after_copy entry done
  refine ⟨{
    layout := stackInput_wellFormed _ (by simpa [input, count] using fits)
    size64 := by change 328 < 2^64; decide
    accessible := by change 328 ≤ 328; decide
    headerFits := by decide
    length := by rw [messageCount]; omega
    messageAligned := ?_
    digestAligned := ?_
    stackAligned := ?_
    stackAvailable := ?_
    inputValid := by rw [inputShape]; exact inputValid
    outputValid := outputShape.symm ▸ resources.digestValid
    stackValid := frameShape.symm ▸ frameValid
    imageValid := resources.imageValid
    outputInput := by rw [outputShape, inputShape]; exact fun p h => resources.digestSeparate p ⟨h.1, inputOwned p h.2⟩
    outputStack := by rw [outputShape, frameShape]; exact fun p h => resources.digestSeparate p ⟨h.1, frameOwned p h.2⟩
    outputImage := outputShape.symm ▸ resources.digestImage
    stackInput := ?_
    stackImage := by rw [frameShape]; exact fun p h => resources.imageSeparate p ⟨h.2, frameOwned p h.1⟩
    inputAccessible := by rw [inputShape]; exact inputRead
    headerRead := ?_
    payloadRead := ?_
    stackRead := ?_
    stackWrite := ?_
    outputWrite := ?_
    imageRead := ?_
    imageExec := ?_
    sizeValue := encoding.size
    offsetValue := encoding.offset
    countValue := encoding.count
    bytes := fun i => by
      have same (b : ByteArray) (j : Nat) (fit : j < b.size) : b[j]! = b.get! j := by
        cases b with
        | mk data =>
          show (⟨data⟩ : ByteArray)[j]! = data[j]!
          rw [getElem!_pos (⟨data⟩ : ByteArray) j fit, getElem!_pos data j fit]
          rfl
      exact (encoding.bytes i).trans (congrArg UInt8.toBitVec (same _ _ i.isLt))
    pc := ?_
    running := status.trans done.2.2
    codeAligned := codeAligned
    codeBytes := fun i fit => (code i fit).1 }, loaded⟩
  · rw [x0]
    have aligned := stack_16 entry.stack 432 (by decide) (by decide)
    have reduced := congrArg (· % 8) aligned
    change (s.sp - BitVec.ofNat 64 432).toNat % 16 % 8 = 0 at reduced
    rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 16)] at reduced
    exact reduced
  · rw [x1]
    exact resources.digestAligned
  · rw [sp]
    exact stack_16 entry.stack 432 (by decide) (by decide)
  · rw [sp]
    change 416 ≤ (s.sp - BitVec.ofNat 64 432).toNat
    rw [stack_address entry.stack 432 (by decide)]
    have := entry.stack.reserve
    omega
  · rw [frameShape, inputShape]
    intro p hp
    have low := hp.2.1
    have high := hp.1.2
    change (s.sp - BitVec.ofNat 64 432).toNat ≤ p.toNat at low
    change p.toNat < (s.sp - BitVec.ofNat 64 848).toNat + 416 at high
    rw [stack_address entry.stack 432 (by decide)] at low
    rw [stack_address entry.stack 848 (by decide)] at high
    have := entry.stack.reserve
    omega
  · intro p hp
    apply inputRead
    change ((digestChild s copied sha keccak).readReg64 .x0).toNat ≤ p.toNat ∧
      p.toNat < ((digestChild s copied sha keccak).readReg64 .x0).toNat + 24 at hp
    rw [x0] at hp
    exact ⟨hp.1, by have := hp.2; change p.toNat < (stackInputAddress s).toNat + 328; omega⟩
  · intro p hp
    apply inputRead
    change ((digestChild s copied sha keccak).readReg64 .x0 + 24#64).toNat ≤ p.toNat ∧
      p.toNat < ((digestChild s copied sha keccak).readReg64 .x0 + 24#64).toNat + (message s).bytes.size at hp
    rw [x0, show stackInputAddress s + 24#64 = stackPayloadAddress s from rfl,
      header_address entry.stack, messageCount] at hp
    change (stackInputAddress s).toNat ≤ p.toNat ∧ p.toNat < (stackInputAddress s).toNat + 328
    omega
  · intro p hp
    rw [frameShape] at hp
    change (digestChild s copied sha keccak).mem.canRead p 1 = true
    rw [mem]
    exact after_copy_readable entry done (resources.stackRead p (frameOwned p hp))
  · intro p hp
    rw [frameShape] at hp
    change (digestChild s copied sha keccak).mem.canWrite p 1 = true
    rw [mem]
    exact after_copy_writable entry done (entry.stack.writable p (frameOwned p hp))
  · intro p hp
    rw [outputShape] at hp
    change (digestChild s copied sha keccak).mem.canWrite p 1 = true
    rw [mem]
    exact after_copy_writable entry done (resources.digestWrite p hp)
  · intro p hp
    obtain ⟨perm, noLazy⟩ := codePerm p hp
    change child.mem.canRead p 1 = true
    simp [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree, perm, noLazy, Perm.rx]
  · intro p hp
    obtain ⟨perm, _⟩ := codePerm p hp
    change child.mem.canExec p 1 = true
    simp [Memory.canExec, Memory.allPerm, perm, Perm.rx]
  · exact pc.trans (if_pos selected)

end Discv5.Hash.ARM64
