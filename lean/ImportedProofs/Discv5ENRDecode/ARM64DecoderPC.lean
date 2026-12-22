import ImportedProofs.Discv5ENRDecode.ARM64CallerCode
import ImportedProofs.Discv5ENRDecode.ARM64VerifyCode
import ImportedProofs.Discv5ENRDecode.ARM64HelperCode
import ImportedProofs.Discv5ENRDecode.ARM64ScheduledResult

namespace Discv5.ENRDecode.ARM64

open Arm64 Image Discv5.Imported
open Discv5.Hash.ARM64 (CallWords)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

/-- Exact instruction extents, excluding embedded tables, padding, and
    SHA-256, which is unreachable at both of this decoder's hash sites. -/
def decoderPC (base : BitVec 64) (target : Callee → BitVec 64)
    (keccak : BitVec 64) (calls : CallWords) (pc : BitVec 64) : Prop :=
  CodeSite (program base target) pc ∨
  ShortSite (target .zero) 10 pc ∨
  ShortSite (target .copy) 12 pc ∨
  ShortSite (target .loadBE) 8 pc ∨
  ShortSite (target .rlpHeader) 19 pc ∨
  CodeSite (Rlp.ARM64.program (target .rlpDecode)) pc ∨
  CodeSite (Discv5.Hash.ARM64.program (target .hash) calls) pc ∨
  CodeSite (Crypto.Keccak256.ARM64.program keccak) pc ∨
  (∃ r, CodeSite (Crypto.Secp256k1.Decompress.ARM64.imagesAt (target .decompress) r) pc) ∨
  ∃ r, Discv5.IDVerify.Supplier.ARM64.required r ∧
    CodeSite (Discv5.IDVerify.Supplier.ARM64.images (target .verify) r) pc

theorem EntryBuffers.platformImage {base target encoded scratch out stack off wire initial}
    {sha keccak : BitVec 64} {calls : CallWords}
    (entry : EntryBuffers base target encoded scratch out stack off wire initial)
    (parser : ParserCallImages base target scratch out stack initial.mem)
    (images : AuthenticationImages base target sha keccak calls scratch out stack initial)
    (bindings : ParserCalls base target) (auth : AuthenticationCalls base target)
    (extent : ∀ pc : BitVec 64, pc.toNat % 4 = 0 → initial.mem.canExec pc 4 = true →
      decoderPC base target keccak calls pc) :
    PlatformImage (program base target) initial.mem := by
  apply platformOfWords
  intro pc align exec
  rcases extent pc align exec with here | zero | copy | load | header | rlp | hash | digest |
    ⟨r, point⟩ | ⟨r, req, verify⟩
  · exact here.safe entry.code (callerCode bindings auth)
  · exact safeZero zero parser.zero
  · exact safeCopy copy parser.parser.copy
  · exact safeLoadBE load parser.parser.load
  · exact safeRLPHeader header images.header.loaded
  · exact rlp.safe parser.rlp (rlpCode _)
  · exact hash.safe images.hash.wrapperLoaded (hashCode images.hash)
  · exact digest.safe images.hash.keccakLoaded (keccakCode _)
  · exact point.safe (images.decompress.code r) (decompressCode _ r)
  · exact verify.safe (images.verify.code r req) (verifyCode _ r)

end Discv5.ENRDecode.ARM64
