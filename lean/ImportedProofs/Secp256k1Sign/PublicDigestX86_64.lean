import ImportedProofs.Secp256k1Sign.PublicCopiesX86_64

namespace Discv5.IDSign.X86_64

open X86
open Crypto.Baseline (Authority BorrowScope)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Environment Event)
open Discv5.IDVerify.X86_64 (digestSetup digest_setup_effect)
open Discv5.Hash.X86_64 (SamePublic)
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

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

theorem TimedDigest.same_trace {oa ob : BorrowScope} {ea : Environment oa} {eb : Environment ob}
    {base other sha keccak : Val} {layout : LinkLayout} {la ra : Authority}
    {shaWord keccakWord : UInt32} {atick btick anext bnext : Nat} {s t out next a b : Cpu}
    {traceA traceB : List Event}
    (left : TimedDigest ea base layout la sha keccak shaWord keccakWord atick anext s out traceA)
    (right : TimedDigest eb other layout ra sha keccak shaWord keccakWord btick bnext t next traceB)
    (x : DigestCallState base a (Edge.digest.enter layout base (execute digestSetup s)))
    (y : DigestCallState other b (Edge.digest.enter layout other (execute digestSetup t)))
    (same : PublicInput a b) (address : base = other)
    (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) :
    hashCallerTrace layout s ++ traceA = hashCallerTrace layout t ++ traceB := by
  subst other
  obtain ⟨setupEq,fields⟩ := x.public_arguments y same pc ls lt
  obtain ⟨m,events,_,_,_,ran,link,rfl,_⟩ := left
  obtain ⟨n,second,_,_,_,ran',link',rfl,_⟩ := right
  have zero : (Edge.digest.enter layout base (execute digestSetup s)).regs.get .rcx = 0#64 :=
    (digest_setup_effect s ls).selector
  have zero' : (Edge.digest.enter layout base (execute digestSetup t)).regs.get .rcx = 0#64 :=
    (digest_setup_effect t lt).selector
  have publicArgs : SamePublic ({Edge.digest.enter layout base (execute digestSetup s) with mem := m})
      ({Edge.digest.enter layout base (execute digestSetup t) with mem := n}) :=
    ⟨fields.1, fields.2.1, fields.2.2, link.trans link'.symm, zero.trans zero'.symm⟩
  exact congrArg₂ List.append setupEq (ran.sameTrace ran' publicArgs).2

end Discv5.IDSign.X86_64
