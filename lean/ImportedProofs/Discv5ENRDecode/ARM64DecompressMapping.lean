import ImportedProofs.Discv5ENRDecode.ARM64EntryParser
import ImportedProofs.Discv5ENRDecode.ARM64AuthenticationMapping

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Crypto.Baseline (Region)
open Crypto.AES128GCMAE.ARM64 (Readable)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid disjoint_subsets stackRegion)
open Crypto.Secp256k1.Decompress.ARM64
  renaming stackBuffer → decompressStack, inputBuffer → decompressInput, outputBuffer → decompressOutput

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

abbrev decompressImageRegion := Expand.image
abbrev DecompressImageMap := Expand.Loaded

theorem decompressGrants_atAuthentication {base target encoded scratch table out stack off wire rows r s n sp}
    (layout : CallerLayout encoded scratch out stack)
    (auth : PairAuthentication base target encoded table out sp off wire rows r s n)
    (loan : PairLoan base target encoded table out sp)
    (scratchPtr : s.readReg64 .x20 = scratch.base)
    (stackPtr : s.sp = stack.base + 1856#64)
    (aligned : s.sp.toNat % 16 = 0)
    (scratchAligned : scratch.base.toNat % 8 = 0)
    (outAligned : out.base.toNat % 8 = 0)
    (scratchCapacity : 10240 ≤ scratch.bytes)
    (stackMap : MutableMapping s.mem stack)
    (scratchMap : MutableMapping s.mem scratch)
    (imageMap : DecompressImageMap (target .decompress) (base + 0x3e0) s.mem)
    (stackCode : stack.Disjoint (decompressImageRegion (target .decompress)))
    (scratchCode : scratch.Disjoint (decompressImageRegion (target .decompress)))
    (outCode : out.Disjoint (decompressImageRegion (target .decompress))) :
    DecompressCallGrants (decompressEntry base target (requiredKeysGate base s)) := by
  let call := decompressEntry base target (requiredKeysGate base s)
  have callPC : call.pc = target .decompress := rfl
  have callSP : call.sp = s.sp := rfl
  have callInput : decompressInput call = regionSlice out 32 33 := by
    change (⟨s.readReg64 .x21 + 32#64, 33⟩ : Region) = _
    rw [auth.outReg]
    rfl
  have callPoint : decompressOutput call = regionSlice scratch 376 64 := by
    change (⟨s.readReg64 .x20 + 376#64, 64⟩ : Region) = _
    rw [scratchPtr]
    rfl
  have callStack : decompressStack call = regionSlice stack 1120 736 :=
    callerStack_slice (callSP.trans stackPtr) (by decide)
  have same (a : BitVec 64) (h : ¬ out.Contains a) : call.mem.cells a = s.mem.cells a := by
    change (s.mem.write64 (s.readReg64 .x21 + 128#64) (s.readReg64 .x27)).cells a = _
    rw [auth.outReg]
    apply writeWord_outside
    intro i hi eq
    apply h
    apply sliceInRegion loan.outValid (off := 128) (n := 8) (by have := loan.outFit; omega)
    exact ⟨i, hi, eq⟩
  have sameImage (a : BitVec 64) (h : (decompressImageRegion (target .decompress)).Contains a) :
      call.mem.cells a = s.mem.cells a :=
    same a (fun x => outCode a ⟨x, h⟩)
  have samePerm (a : BitVec 64) : call.mem.perm a = s.mem.perm a := by
    change (s.mem.write64 (s.readReg64 .x21 + 128#64) (s.readReg64 .x27)).perm a = _
    rw [Discv5.Bucket.ARM64.write64_bytes]
    exact Discv5.Copy.ARM64.writeBytes_perm _ _ _ _
  have imageAddress : Expand.image call.pc = decompressImageRegion (target .decompress) := rfl
  have insideStack := regionSlice_inside stack 1120 736 layout.stackValid (by rw [layout.stackWidth]; decide)
  have insideOut := regionSlice_inside out 32 33 loan.outValid (by have := loan.outFit; omega)
  have insideScratch := regionSlice_inside scratch 376 64 layout.scratchValid (by omega)
  have capStack : 1120 + 736 ≤ stack.bytes := by rw [layout.stackWidth]; decide
  have capPoint : 376 + 64 ≤ scratch.bytes := by omega
  have keyReadable : Readable call.mem (decompressInput call) := by
    rw [callInput]
    refine ⟨regionSlice_valid out 32 33 loan.outValid (by have := loan.outFit; omega), fun a h => ?_⟩
    change (s.mem.write64 (s.readReg64 .x21 + 128#64) (s.readReg64 .x27)).canRead a 1 = true
    exact Crypto.ARM64.Imported.canRead_write64 _ _ _ _ _ (auth.memory.outputRead a (insideOut a h))
  have lr : call.readReg64 .lr = base + 0x3e0 := by simp [call, decompressEntry, Reg.lr]
  have loaded : Expand.Loaded call.pc (call.readReg64 .lr) call.mem := by
    rw [lr, callPC]
    exact imageMap.transfer sameImage
  refine ⟨auth.running, callSP.symm ▸ Nat.le_trans (by decide)
      (callerStack_room layout.stackValid layout.stackWidth stackPtr), callSP.symm ▸ aligned,
    ?_, ?_, ?_, keyReadable, callPoint.symm ▸ (scratchMap.ofPerm samePerm).slice capPoint,
    callStack.symm ▸ (stackMap.ofPerm samePerm).slice capStack, ?_, ?_, ?_, ?_, ?_, loaded⟩
  · rw [lr, BitVec.toNat_add]
    have al : base.toNat % 4 = 0 := (Crypto.ARM64.Imported.codeLoaded_iff.mp auth.memory.caller).1
    change (base.toNat + 992) % 2^64 % 4 = 0
    omega
  · rw [callInput]
    change (out.base + 32#64).toNat % 8 = 0
    rw [BitVec.toNat_add]
    change (out.base.toNat + 32) % 2^64 % 8 = 0
    omega
  · rw [callPoint]
    change (scratch.base + 376#64).toNat % 8 = 0
    rw [BitVec.toNat_add]
    change (scratch.base.toNat + 376) % 2^64 % 8 = 0
    omega
  · rw [callStack, callInput]
    exact disjoint_subsets (fun a h => layout.outputStack a ⟨h.2, h.1⟩) insideStack insideOut
  · rw [callStack, callPoint]
    exact disjoint_subsets (fun a h => layout.scratchStack a ⟨h.2, h.1⟩) insideStack insideScratch
  · rw [callStack, imageAddress]
    exact disjoint_subsets stackCode insideStack (fun _ h => h)
  · rw [callPoint, callInput]
    exact disjoint_subsets layout.scratchOutput insideScratch insideOut
  · rw [callPoint, imageAddress]
    exact disjoint_subsets scratchCode insideScratch (fun _ h => h)

end Discv5.ENRDecode.ARM64
