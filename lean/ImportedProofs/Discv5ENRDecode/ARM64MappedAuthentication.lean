import ImportedProofs.Discv5ENRDecode.ARM64VerifyGrants

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Crypto.Baseline (Region)
open Discv5.Hash.ARM64 (CallWords)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

structure AuthenticationImages (base : BitVec 64) (target : Callee → BitVec 64)
    (sha keccak : BitVec 64) (calls : CallWords) (scratch out stack : Region) (s : State) : Prop where
  callerScratch : ∀ i < (program base target).code.length, ¬ scratch.Contains (base + BitVec.ofNat 64 i)
  hash : HashImageMap (target .hash) (target .copy) sha keccak calls s.mem
  hashStack : HashImagesApart (target .hash) (target .copy) sha keccak stack
  hashScratch : HashImagesApart (target .hash) (target .copy) sha keccak scratch
  hashOut : HashImagesApart (target .hash) (target .copy) sha keccak out
  header : HeaderImageMap base target stack scratch out s.mem
  decompress : DecompressImageMap (target .decompress) (base + 0x3e0) s.mem
  decompressStack : stack.Disjoint (decompressImageRegion (target .decompress))
  decompressScratch : scratch.Disjoint (decompressImageRegion (target .decompress))
  decompressOut : out.Disjoint (decompressImageRegion (target .decompress))
  verify : VerifyImageMap (target .verify) (base + 0x47c) s
  verifyStack : stack.Disjoint (verifyImageRegion (target .verify))
  verifyScratch : scratch.Disjoint (verifyImageRegion (target .verify))
  verifyOut : out.Disjoint (verifyImageRegion (target .verify))

theorem AuthenticationImages.move {base target sha keccak calls scratch out stack s} {t : State}
    (images : AuthenticationImages base target sha keccak calls scratch out stack s)
    (perm : ∀ a, t.mem.perm a = s.mem.perm a)
    (frame : ∀ a, ¬ stack.Contains a → ¬ scratch.Contains a → ¬ out.Contains a →
      t.mem.cells a = s.mem.cells a) :
    AuthenticationImages base target sha keccak calls scratch out stack t := by
  have cells {region : Region} (st : stack.Disjoint region) (sc : scratch.Disjoint region)
      (o : out.Disjoint region) (a : BitVec 64) (hit : region.Contains a) : t.mem.cells a = s.mem.cells a :=
    frame a (fun h => st a ⟨h, hit⟩) (fun h => sc a ⟨h, hit⟩) (fun h => o a ⟨h, hit⟩)
  exact ⟨images.callerScratch,
    images.hash.transport images.hashStack images.hashScratch images.hashOut frame,
    images.hashStack, images.hashScratch, images.hashOut, images.header.move perm frame,
    images.decompress.transfer (cells images.decompressStack images.decompressScratch images.decompressOut),
    images.decompressStack, images.decompressScratch, images.decompressOut,
    images.verify.transport (cells images.verifyStack images.verifyScratch images.verifyOut),
    images.verifyStack, images.verifyScratch, images.verifyOut⟩

/-- Discharge every nested authentication call from the parser's actual output.
    Malformed rows, missing required keys and rejected points require no success premise. -/
theorem AuthenticationMemory.grants {base target sha keccak calls encoded scratch out stack s initial}
    {table sp off wire rows r n}
    (mem : AuthenticationMemory base target (target .copy) sha keccak calls encoded scratch out stack s)
    (images : AuthenticationImages base target sha keccak calls scratch out stack s)
    (align : scratch.base.toNat % 8 = 0)
    (loan : PairLoan base target encoded table out sp)
    (cont : ParserContinuation base target encoded table out sp off wire r s)
    (auth : PairAuthentication base target encoded table out sp off wire rows r s n)
    (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows) (shape : acceptedPrefix wire rows)
    (bounded : wire.size ≤ 300) (isolation : AuthenticationIsolation encoded table out s)
    (saved : SavedReturnFrame initial s) :
    AuthenticationGrants base target (target .copy) sha keccak calls initial s := by
  have source := mem.source loan cont auth parsed shape bounded
  refine ⟨fun _ => decompressGrants_atAuthentication mem.layout auth loan mem.scratchPtr mem.stackPtr
    mem.aligned align mem.address mem.capacity mem.stackMap mem.scratchMap images.decompress images.decompressStack
    images.decompressScratch images.decompressOut,
    fun _ serial _ perm _ published =>
      mem.digestGrants source loan isolation images.header align serial perm published, ?_⟩
  intro point node signed rebuilt ready serial _ perm _ first sig copy hash
  have nodeRegs := afterPointHashRegisters serial first.serial
  have signedRegs := nodeRegs.trans (afterSignatureRegisters sig)
  have keepSigned (a : BitVec 64) (h : ¬ AuthenticationWrites s a) : signed.mem.cells a = s.mem.cells a :=
    (afterSignatureFrame nodeRegs sig (fun hit => h hit.subset)).trans (afterPointHashFrame serial first.serial h)
  have signedSource := source.transport loan isolation mem.outPtr signedRegs keepSigned
  have width := contentWithinHashCapacity (signedSource.geometry base target) bounded
  obtain ⟨values, keep⟩ := mem.verifyInputs auth loan isolation serial perm first sig copy width hash
  have frame := readyKeepsReturnFrame loan auth isolation saved serial first.serial sig copy (by omega) hash.serial
  refine values.grants align (images.verify.transport ?_) images.verifyStack images.verifyScratch frame
  intro a h
  exact mem.protectedCells (t := ready) keep a (fun hit => images.verifyStack a ⟨hit, h⟩)
    (fun hit => images.verifyScratch a ⟨hit, h⟩) (fun hit => images.verifyOut a ⟨hit, h⟩)

end Discv5.ENRDecode.ARM64
