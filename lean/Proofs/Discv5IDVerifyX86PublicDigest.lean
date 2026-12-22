import Proofs.Discv5IDVerifyX86PublicWrapper
import Proofs.Discv5IDVerifyX86PublicInputs

namespace Discv5.IDVerify.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.IDVerify.Supplier.X86_64 (NativeResult Data)

theorem DigestCallState.public_arguments {base : Val} {layout : LinkLayout} {a b s t : Cpu}
    (left : DigestCallState base a (Edge.digest.enter layout base (execute digestSetup s)))
    (right : DigestCallState base b (Edge.digest.enter layout base (execute digestSetup t)))
    (same : PublicInput a b) (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) :
    hashCallerTrace layout s = hashCallerTrace layout t ∧
    let childA := Edge.digest.enter layout base (execute digestSetup s)
    let childB := Edge.digest.enter layout base (execute digestSetup t)
    childA.regs.get .rdi = childB.regs.get .rdi ∧ childA.regs.get .rdx = childB.regs.get .rdx ∧
      childA.regs.get .rsp = childB.regs.get .rsp := by
  have stack := left.stack.trans ((congrArg (· - 256#64) same.stack).trans right.stack.symm)
  have source := left.source.trans ((congrArg (· - 248#64) same.stack).trans right.source.symm)
  have digest := left.output.trans ((congrArg (fun x => x - 248#64 + 160#64) same.stack).trans right.output.symm)
  have readyPC := (digest_setup_effect s ls).pc.trans ((congrArg (· + 18#64) pc).trans (digest_setup_effect t lt).pc.symm)
  refine ⟨?_, source, digest, stack⟩
  change (execute digestSetup s).regs.get .rsp - 8#64 = (execute digestSetup t).regs.get .rsp - 8#64 at stack
  simp only [hashCallerTrace, digest_setup_trace_public pc ls lt, readyPC, stack]

theorem VerifyBoundary.setup_public {base : Val} {layout : LinkLayout} {a b s t : Cpu}
    (left : VerifyBoundary base layout a (verifierCall layout base (execute verifySetup s)))
    (right : VerifyBoundary base layout b (verifierCall layout base (execute verifySetup t)))
    (same : PublicInput a b) (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) :
    verifierSetupTrace layout s = verifierSetupTrace layout t := by
  have stack := left.stackPtr.trans ((congrArg (· - 256#64) same.stack).trans right.stackPtr.symm)
  have readyPC := (verify_setup_effect s ls).pc.trans ((congrArg (· + 18#64) pc).trans (verify_setup_effect t lt).pc.symm)
  change (execute verifySetup s).regs.get .rsp - 8#64 = (execute verifySetup t).regs.get .rsp - 8#64 at stack
  simp only [verifierSetupTrace, verify_setup_trace_public pc ls lt, readyPC, stack]

theorem VerifyBoundary.tail_public {base : Val} {layout : LinkLayout} {a b s t u v : Cpu}
    (left : VerifyBoundary base layout a (verifierCall layout base (execute verifySetup s)))
    (right : VerifyBoundary base layout b (verifierCall layout base (execute verifySetup t)))
    (same : PublicInput a b)
    (inputA : Data (verifierCall layout base (execute verifySetup s)) (inputs a))
    (inputB : Data (verifierCall layout base (execute verifySetup t)) (inputs b))
    (ranA : NativeResult (verifierCall layout base (execute verifySetup s)) u)
    (ranB : NativeResult (verifierCall layout base (execute verifySetup t)) v)
    (target : canonical (base + 0xa3#64) = true) : returnTrace u = returnTrace v := by
  have pcA := ranA.pc.trans left.linkWord
  have pcB := ranB.pc.trans right.linkWord
  have stack := left.stackPtr.trans ((congrArg (· - 256#64) same.stack).trans right.stackPtr.symm)
  have pub := same.verifier left right inputA inputB
  have sameValue := congrArg Supplier.result pub.data.value
  have statusEq := ranA.status.trans ((congrArg
    (fun answer : Discv5.Imported.Secp256k1Verify.Result => BitVec.ofNat 64 answer.status)
    sameValue).trans ranB.status.symm)
  exact return_trace_public (pcA.trans pcB.symm)
    (ranA.sp.trans ((congrArg (· + 8#64) stack).trans ranB.sp.symm)) ranA.live ranB.live statusEq
    (by rw [pcA, BitVec.add_assoc]; exact target)

end Discv5.IDVerify.X86_64
