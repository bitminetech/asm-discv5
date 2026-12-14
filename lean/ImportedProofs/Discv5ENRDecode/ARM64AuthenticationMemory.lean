import ImportedProofs.Discv5ENRDecode.ARM64HashImageFrame

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Crypto.Baseline (Region)
open Discv5.Imported.Secp256k1Decompress.ARM64 (SerialResult)
open Discv5.Hash.ARM64 (CallWords)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- The pointers, permissions and loaded images used throughout authentication.
    This predicate does not require temporary storage to be initialized. -/
structure AuthenticationMemory (base : BitVec 64) (target : Callee → BitVec 64)
    (copy sha keccak : BitVec 64) (calls : CallWords)
    (encoded scratch out stack : Region) (s : State) : Prop where
  layout : CallerLayout encoded scratch out stack
  scratchPtr : s.readReg64 .x20 = scratch.base
  outPtr : s.readReg64 .x21 = out.base
  stackPtr : s.sp = stack.base + 1856#64
  aligned : s.sp.toNat % 16 = 0
  capacity : 10240 ≤ scratch.bytes
  size : out.bytes = 3208
  address : out.base.toNat % 8 = 0
  stackMap : MutableMapping s.mem stack
  scratchMap : MutableMapping s.mem scratch
  outMap : MutableMapping s.mem out
  images : HashImageMap (target .hash) copy sha keccak calls s.mem
  stackApart : HashImagesApart (target .hash) copy sha keccak stack
  scratchApart : HashImagesApart (target .hash) copy sha keccak scratch
  outApart : HashImagesApart (target .hash) copy sha keccak out
  caller : (program base target).CodeLoaded s.mem
  codeApart : ∀ i < (program base target).code.length,
    let a := base + BitVec.ofNat 64 i
    ¬ stack.Contains a ∧ ¬ scratch.Contains a ∧ ¬ out.Contains a

namespace AuthenticationMemory

variable {base target copy sha keccak calls encoded scratch out stack s}
    (mem : AuthenticationMemory base target copy sha keccak calls encoded scratch out stack s)
include mem

theorem move {t : State}
    (regs : AuthenticationRegisters s t)
    (perm : ∀ a, t.mem.perm a = s.mem.perm a)
    (frame : ∀ a, ¬ AuthenticationWrites s a → t.mem.cells a = s.mem.cells a) :
    AuthenticationMemory base target copy sha keccak calls encoded scratch out stack t := by
  have cells (a : BitVec 64) (st : ¬ stack.Contains a) (sc : ¬ scratch.Contains a)
      (o : ¬ out.Contains a) : t.mem.cells a = s.mem.cells a := by
    apply frame
    intro hit
    have bound := mem.capacity
    have bytes := mem.size
    have inside := mem.layout.authenticationWrites_inRegions mem.scratchPtr mem.outPtr
      mem.stackPtr (by omega) mem.outMap.valid (by omega) hit
    exact inside.elim st (fun h => h.elim sc o)
  refine ⟨mem.layout, regs.scratch.trans mem.scratchPtr, regs.out.trans mem.outPtr,
    regs.sp.trans mem.stackPtr, by rw [regs.sp]; exact mem.aligned, mem.capacity, mem.size,
    mem.address, mem.stackMap.ofPerm perm, mem.scratchMap.ofPerm perm, mem.outMap.ofPerm perm,
    mem.images.transport mem.stackApart mem.scratchApart mem.outApart cells,
    mem.stackApart, mem.scratchApart, mem.outApart, codeLoaded_sameCells mem.caller ?_, mem.codeApart⟩
  intro i hi
  obtain ⟨st, sc, o⟩ := mem.codeApart i hi
  exact cells _ st sc o

theorem afterDecompression {point : State}
    (serial : SerialResult (decompressEntry base target (requiredKeysGate base s)) point)
    (perm : ∀ a, point.mem.perm a = s.mem.perm a) :
    AuthenticationMemory base target copy sha keccak calls encoded scratch out stack
      (decompressReturnGate base point) :=
  mem.move (afterDecompressRegisters serial) perm (fun _ => afterDecompressFrame serial)

theorem pointHash {point : State}
    (serial : SerialResult (decompressEntry base target (requiredKeysGate base s)) point)
    (perm : ∀ a, point.mem.perm a = s.mem.perm a)
    (published : ∀ i < 64, point.mem.isLazyFree
      ((decompressEntry base target (requiredKeysGate base s)).readReg64 .x1 + BitVec.ofNat 64 i) = false) :
    HashCallGrants (target .hash) copy sha keccak calls
      (pointHashEntry base target (decompressReturnGate base point)) := by
  have next := mem.afterDecompression serial perm
  have ready : ∀ i < 64, point.mem.isLazyFree (scratch.base + 376#64 + BitVec.ofNat 64 i) = false := by
    rw [← mem.scratchPtr]
    exact published
  exact pointHashGrants_ofMap next.layout serial.running next.scratchPtr next.outPtr next.stackPtr
    next.aligned next.capacity next.size next.address next.stackMap next.scratchMap next.outMap ready
    next.images next.stackApart next.outApart

end AuthenticationMemory
end Discv5.ENRDecode.ARM64
