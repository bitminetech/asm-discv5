import Proofs.Discv5IDVerifyRISCV64Public

namespace Discv5.IDVerify.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite)
open Discv5.Hash.RISCV64 (wrapperStack wrapperFrame)
open Crypto.Baseline (Region)

structure ReadOnlyByte (initial : CPU) (p : Addr) : Prop where
  saves : ∀ i < 104, p ≠ frameSP initial + BitVec.ofNat 64 i
  payload : ∀ i < 155, p ≠ frameSP initial + 112#64 + BitVec.ofNat 64 i
  hash : HashExclusion initial p
  verifier : ¬(Crypto.HMACSHA256.stackRegion (frameSP initial) 1936).Contains p
  output : ¬(IDVerify.RISCV64.output initial).Contains p

theorem ObservedInvocation.read_only {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {linked : LinkLayout} {initial logical : CPU} {entered final : RegisterMachine}
    {env : Nat → Option (PeerWrite layout ordinary)} {tick : Nat}
    (run : ObservedInvocation layout ordinary linked env tick entered final initial logical)
    (p : Addr) (seen : layout.observed p) (readOnly : ReadOnlyByte initial p) :
    logical.mem.read8 p = initial.mem.read8 p := by
  obtain ⟨_, _, _, _, _, _, before, hashed, returned, earlier, fourth, copied, hashedRun, verified, logicalEq⟩ := run.run
  have afterCopies := earlier.destination_byte fourth p seen readOnly.saves readOnly.payload
  obtain ⟨offWrapper, offSHA, offDigest⟩ := readOnly.hash.at_call (linked := linked) copied.sequence
  have afterHash := hashedRun.frame p offWrapper offSHA offDigest
  let child := verifierEntry linked (linkedAddress linked) (Edge.verify.prepare hashed)
  have args := verifier_arguments_after_hash copied.sequence hashedRun.returns hashedRun.pc
  have stack : Discv5.Imported.Secp256k1Verify.RISCV64.stack child =
      Crypto.HMACSHA256.stackRegion (frameSP initial) 1936 := by
    unfold Discv5.Imported.Secp256k1Verify.RISCV64.stack
    rw [show child.reg 2 = _ from args.stackPtr]
  have output : Discv5.Imported.Secp256k1Verify.RISCV64.destination child = IDVerify.RISCV64.output initial := by
    change Region.mk (child.reg 13) 8 = Region.mk (initial.reg 14) 8
    rw [show child.reg 13 = _ from args.outputPtr]
  have afterVerify := verified.frame p seen (stack.symm ▸ readOnly.verifier) (output.symm ▸ readOnly.output)
  rw [logicalEq]
  exact afterVerify.trans (afterHash.trans afterCopies)

end Discv5.IDVerify.RISCV64
