import ImportedProofs.Discv5ENRDecode.ARM64VerifyImageFrame

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Crypto.Baseline (Region)
open Crypto.AES128GCMAE.ARM64 (Readable)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Discv5.Imported.Secp256k1Decompress.ARM64 (SerialResult)
open Discv5.Copy.ARM64 (readBytes_length writeBytes_outside)
open Discv5.Zero.ARM64 (Within)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

theorem AuthenticationMemory.readSignature {base target copy sha keccak calls encoded scratch out stack s signed}
    (mem : AuthenticationMemory base target copy sha keccak calls encoded scratch out stack s)
    (sig : SignatureCopied s signed) : Readable signed.mem (regionSlice scratch 8 64) := by
  rw [sig.memory, mem.scratchPtr]
  have cap := mem.capacity
  have value := mem.scratchMap.readWritten 8
    (Discv5.Copy.ARM64.readBytes s.mem
      (s.readReg64 .x22 + s.mem.read64 (s.mem.read64 (s.sp + 104#64) + 8#64)) 64)
    (by rw [readBytes_length]; omega)
  rw [readBytes_length] at value
  exact value

theorem AuthenticationMemory.keptSignature {base target copy sha keccak calls encoded scratch out stack s rebuilt ready}
    (mem : AuthenticationMemory base target copy sha keccak calls encoded scratch out stack s)
    (sig : Readable s.mem (regionSlice scratch 8 64))
    (rebuiltValue : ContentRebuilt base target s rebuilt)
    (width : (rebuiltContent (contentHeaderEntry base target s)).length ≤ 245)
    (hashed : PublishedHash (target .hash) calls (contentHashEntry base target rebuilt) ready) :
    Readable ready.mem (regionSlice scratch 8 64) := by
  have cap := mem.capacity
  have next := mem.afterRebuild rebuiltValue (by omega)
  refine Readable.sameCells sig ?_
  intro a h
  have sigIn := regionSlice_inside scratch 8 64 mem.layout.scratchValid (by omega) a h
  have prior : rebuilt.mem.cells a = s.mem.cells a := by
    rw [rebuiltValue.memory, contentHeaderOutput, mem.scratchPtr]
    apply writeBytes_outside
    exact differentSlices (a := 8) (b := 72) (n := 64) (Nat.le_refl 72) (by omega) (regionWithin h)
  refine (hashed.serial.footprint a ?_ ?_).trans prior
  · intro inside
    have here := regionWithin inside
    change Within (rebuilt.sp - 848#64) 848 a at here
    rw [next.stackPtr, BitVec.sub_eq_add_neg, BitVec.add_assoc] at here
    exact mem.layout.scratchStack a ⟨sigIn, sliceInRegion mem.layout.stackValid (off := 1008)
      (n := 848) (by rw [mem.layout.stackWidth]; decide) here⟩
  · intro inside
    have here := regionWithin inside
    change Within (rebuilt.readReg64 .x20 + 440#64) 32 a at here
    rw [next.scratchPtr] at here
    exact differentSlices (a := 8) (b := 440) (n := 64) (m := 32) (by decide) (by decide) (regionWithin h) here

structure VerifyInputs (base : BitVec 64) (target : Callee → BitVec 64)
    (copy sha keccak : BitVec 64) (calls : Discv5.Hash.ARM64.CallWords)
    (encoded scratch out stack : Region) (ready : State) : Prop where
  memory : AuthenticationMemory base target copy sha keccak calls encoded scratch out stack ready
  live : ready.status = .Running
  key : Readable ready.mem (regionSlice out 32 33)
  signature : Readable ready.mem (regionSlice scratch 8 64)
  digest : Readable ready.mem (regionSlice scratch 440 32)

theorem AuthenticationMemory.verifyInputs {base target copy sha keccak calls encoded scratch out stack s}
    {table sp off wire rows r n point node signed rebuilt ready}
    (mem : AuthenticationMemory base target copy sha keccak calls encoded scratch out stack s)
    (auth : PairAuthentication base target encoded table out sp off wire rows r s n)
    (loan : PairLoan base target encoded table out sp)
    (isolation : AuthenticationIsolation encoded table out s)
    (serial : SerialResult (decompressEntry base target (requiredKeysGate base s)) point)
    (perm : ∀ a, point.mem.perm a = s.mem.perm a)
    (hash : PublishedHash (target .hash) calls (pointHashEntry base target (decompressReturnGate base point)) node)
    (sig : SignatureCopied node signed) (copying : ContentRebuilt base target signed rebuilt)
    (width : (rebuiltContent (contentHeaderEntry base target signed)).length ≤ 245)
    (hashed : PublishedHash (target .hash) calls (contentHashEntry base target rebuilt) ready) :
    VerifyInputs base target copy sha keccak calls encoded scratch out stack ready ∧
      (∀ a, ¬ AuthenticationWrites s a → ready.mem.cells a = s.mem.cells a) := by
  have nodeMem := mem.afterNode serial perm hash
  have signedMem := nodeMem.afterSignature sig
  have rebuiltMem := signedMem.afterRebuild copying (by omega)
  have readyMem := rebuiltMem.afterDigest hashed
  have nodeRegs := afterPointHashRegisters serial hash.serial
  have signedRegs := nodeRegs.trans (afterSignatureRegisters sig)
  have rebuiltRegs := signedRegs.trans (afterRebuildRegisters copying)
  have frame (a : BitVec 64) (h : ¬ AuthenticationWrites s a) : ready.mem.cells a = s.mem.cells a := by
    have outside : ¬ AuthenticationScratchWrites s a := fun hit => h hit.subset
    exact (afterContentHashFrame rebuiltRegs hashed.serial outside).trans
      ((afterRebuildFrame signedRegs copying (by omega) outside).trans
        ((afterSignatureFrame nodeRegs sig outside).trans (afterPointHashFrame serial hash.serial h)))
  have cap := mem.capacity
  have size := mem.size
  refine ⟨⟨readyMem, hashed.serial.running, ?_,
    signedMem.keptSignature (nodeMem.readSignature sig) copying width hashed, ?_⟩, frame⟩
  · have before : Readable s.mem out := ⟨loan.outValid, auth.memory.outputRead⟩
    exact Readable.sameCells (Readable.slice before (by omega)) (fun a h =>
      frame a (isolation.keyProtected loan auth.outReg (regionWithin h)))
  · apply (readyMem.scratchMap.slice (off := 440) (len := 32) (by omega)).published
    intro i hi
    change ready.mem.isLazyFree (scratch.base + 440#64 + BitVec.ofNat 64 i) = false
    rw [← rebuiltMem.scratchPtr]
    exact hashed.published i hi

end Discv5.ENRDecode.ARM64
