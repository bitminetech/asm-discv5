import ImportedProofs.Discv5ENRDecode.ARM64HeaderMapping

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.Imported.Secp256k1Decompress.ARM64 (SerialResult)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

theorem AuthenticationMemory.protectedCells {base target copy sha keccak calls encoded scratch out stack s}
    (mem : AuthenticationMemory base target copy sha keccak calls encoded scratch out stack s)
    {t : State} (keep : ∀ a, ¬ AuthenticationWrites s a → t.mem.cells a = s.mem.cells a)
    (a : BitVec 64) (st : ¬ stack.Contains a) (sc : ¬ scratch.Contains a) (o : ¬ out.Contains a) :
    t.mem.cells a = s.mem.cells a := by
  apply keep
  intro hit
  have capacity := mem.capacity
  have size := mem.size
  have inside := mem.layout.authenticationWrites_inRegions mem.scratchPtr mem.outPtr mem.stackPtr
    (by omega) mem.outMap.valid (by omega) hit
  exact inside.elim st (fun h => h.elim sc o)

theorem AuthenticationMemory.source {base target copy sha keccak calls encoded scratch out stack s}
    {table sp off wire rows r n}
    (mem : AuthenticationMemory base target copy sha keccak calls encoded scratch out stack s)
    (loan : PairLoan base target encoded table out sp)
    (cont : ParserContinuation base target encoded table out sp off wire r s)
    (auth : PairAuthentication base target encoded table out sp off wire rows r s n)
    (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows) (shape : acceptedPrefix wire rows)
    (bounded : wire.size ≤ 300) :
    SignatureSource encoded table off wire rows s := by
  refine ⟨auth.memory.authenticationTable, auth.memory.wireRead, auth.wireReg, auth.tableReg,
    cont.signatureReadable loan auth.pc ?_, auth.signatureRow, parsed, shape, bounded⟩
  intro i hi
  apply mem.stackMap.read
  rw [mem.stackPtr, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ mem.layout.stackValid _ (by rw [mem.layout.stackWidth]; omega)

/-- Both hash calls, the signature copy, the list header and the payload copy
    are derived from the same parser state and the original memory grants. -/
theorem AuthenticationMemory.digestGrants {base target sha keccak calls encoded scratch out stack s}
    {table sp off wire rows point}
    (mem : AuthenticationMemory base target (target .copy) sha keccak calls encoded scratch out stack s)
    (src : SignatureSource encoded table off wire rows s)
    (loan : PairLoan base target encoded table out sp)
    (isolation : AuthenticationIsolation encoded table out s)
    (headers : HeaderImageMap base target stack scratch out s.mem)
    (align : scratch.base.toNat % 8 = 0)
    (serial : SerialResult (decompressEntry base target (requiredKeysGate base s)) point)
    (perm : ∀ a, point.mem.perm a = s.mem.perm a)
    (published : ∀ i < 64, point.mem.isLazyFree
      ((decompressEntry base target (requiredKeysGate base s)).readReg64 .x1 + BitVec.ofNat 64 i) = false) :
    DigestCallGrants base target (target .copy) sha keccak calls (decompressReturnGate base point) := by
  have nodeSource (node : State) (hashed : PublishedHash (target .hash) calls
      (pointHashEntry base target (decompressReturnGate base point)) node) :
      SignatureSource encoded table off wire rows node :=
    src.transport loan isolation mem.outPtr (afterPointHashRegisters serial hashed.serial)
      (fun _ => afterPointHashFrame serial hashed.serial)
  have signedInfo (node signed : State) (hashed : PublishedHash (target .hash) calls
      (pointHashEntry base target (decompressReturnGate base point)) node)
      (sig : SignatureCopied node signed) :
      SignatureSource encoded table off wire rows signed ∧ HeaderImageMap base target stack scratch out signed.mem := by
    have regs := afterPointHashRegisters serial hashed.serial
    have keep (a : BitVec 64) (h : ¬ AuthenticationWrites s a) : signed.mem.cells a = s.mem.cells a :=
      (afterSignatureFrame regs sig (fun hit => h hit.subset)).trans (afterPointHashFrame serial hashed.serial h)
    refine ⟨src.transport loan isolation mem.outPtr (regs.trans (afterSignatureRegisters sig)) keep,
      headers.move ?_ (mem.protectedCells (t := signed) keep)⟩
    intro a
    rw [sig.memory, Discv5.Copy.ARM64.writeBytes_perm]
    exact (hashed.permissions a).trans (perm a)
  refine ⟨mem.pointHash serial perm published, ?_, ?_, ?_⟩
  · intro node hash
    exact (nodeSource node hash).copyGrants (mem.afterNode serial perm hash)
      hash.serial.running headers.signatureReturn
  · intro node signed hash sig
    obtain ⟨data, code⟩ := signedInfo node signed hash sig
    exact data.contentGrants ((mem.afterNode serial perm hash).afterSignature sig) code sig.live
  · intro node signed rebuilt hash sig reconstructed
    have data := (signedInfo node signed hash sig).1
    exact ((mem.afterNode serial perm hash).afterSignature sig).contentHash align reconstructed
      (contentWithinHashCapacity (data.geometry base target) data.range)

end Discv5.ENRDecode.ARM64
