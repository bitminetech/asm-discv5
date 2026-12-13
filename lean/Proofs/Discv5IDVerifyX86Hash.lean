import Proofs.Discv5IDVerifyX86Call
import Equal.Discv5HashX86_64
import Proofs.Discv5BucketX86_64Memory
import Proofs.Discv5IDVerifySHA256

namespace Discv5.IDVerify.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64 (DataByte byteView)
open Crypto.ARM64.Imported (memoryBytes32)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Discv5.Bucket.X86_64 (read_write_word)

private abbrev digestEdge : Edge := .digest

def hashAddress (layout : LinkLayout) (base : Val) : Val :=
  base + BitVec.ofInt 64 (digestEdge.destinationOffset layout)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem hash_call {base : Val} {layout : LinkLayout} {a : Authority} {s : Cpu}
    {sha keccak shaWord keccakWord} (pc : s.rip = base + 0x7d#64) (live : s.ms = none)
    (image : loaded (chunks layout) base s) (code : CodeAuthority (chunks layout) base a)
    (spill : ∀ p, DataByte ⟨true, s.regs.get .rsp - 8#64, 8⟩ p → canonical p = true ∧ a.writable p)
    (target : canonical (hashAddress layout base) = true)
    (admitted : Discv5.Hash.X86_64.Entry (hashAddress layout base) sha keccak shaWord keccakWord
      (digestEdge.enter layout base s) 155 a) :
    let child := digestEdge.enter layout base s
    let hashBase := hashAddress layout base
    ∃ out trace,
      LinkedReplay (family base layout) a s
        [(s.rip, digestEdge.branch layout, [⟨true, s.regs.get .rsp - 8#64, 8⟩])] child ∧
      Discv5.Hash.X86_64.Completed hashBase sha keccak shaWord keccakWord child out 155 trace ∧
      Discv5.Hash.X86_64.modeledABI child out ∧ Discv5.Hash.X86_64.digestMatches child out 155 ∧
      out.rip = base + 0x82#64 ∧ out.regs.get .rsp = s.regs.get .rsp ∧ out.ms = none ∧
      (Discv5.Hash.X86_64.allEvents hashBase sha keccak child 155 trace).length ≤
        Discv5.Hash.X86_64.instructionBound child := by
  let child := digestEdge.enter layout base s
  let hashBase := hashAddress layout base
  have so := X86_64.discv5_hash.equal
  have call := digestEdge.replay pc live image code spill target
  obtain ⟨out, trace, ran, stopped, returned, bound⟩ :=
    so.termination.1 hashBase sha keccak shaWord keccakWord child 155 a admitted
  have abi := so.abi hashBase sha keccak shaWord keccakWord child out 155 a trace admitted ran
  have digest := so.reference hashBase sha keccak shaWord keccakWord child out 155 a trace admitted ran
  have restored : out.regs.get .rsp = s.regs.get .rsp := by
    rw [abi.2.1]
    change s.regs.get .rsp - 8#64 + 8#64 = _
    exact BitVec.sub_add_cancel _ _
  have resume : out.rip = base + 0x82#64 := by
    rw [returned]
    exact read_write_word _ _ _
  exact ⟨out, trace, call, ran, abi, digest, resume, restored, stopped, bound⟩

theorem hash_matches_preimage {input : Input} {s out : Cpu}
    (digest : Discv5.Hash.X86_64.digestMatches s out 155) (selected : s.regs.get .rcx = 0#64)
    (payload : (Discv5.Hash.X86_64.messageAt s 155).bytes = input.preimage) :
    memoryBytes32 (byteView out.mem) (s.regs.get .rdx) = input.digest.map UInt8.toBitVec := by
  have bytes := digest.2
  rw [Discv5.Hash.X86_64.reference, if_pos selected] at bytes
  change memoryBytes32 (byteView out.mem) (s.regs.get .rdx) =
    (Crypto.Reference.digest (Discv5.Hash.X86_64.messageAt s 155).bytes).map UInt8.toBitVec at bytes
  rw [payload, linked_digest] at bytes
  exact bytes

end Discv5.IDVerify.X86_64
