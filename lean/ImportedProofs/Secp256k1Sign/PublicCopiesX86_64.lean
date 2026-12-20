import ImportedProofs.Secp256k1Sign.TraceX86_64

namespace Discv5.IDSign.X86_64

open X86
open Crypto.Baseline (Authority BorrowScope)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.X86_64 (Environment)
open Discv5.Copy.X86_64 (PublicEq)

open Discv5.IDVerify.X86_64 (copy_setup_effect)
open Discv5.IDVerify.X86_64.CallerABI (returnPC)

structure PublicInput (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  stack : s.regs.get .rsp = t.regs.get .rsp
  link : returnPC s = returnPC t
  keyAddress : s.regs.get .rdi = t.regs.get .rdi
  challengeAddress : s.regs.get .rsi = t.regs.get .rsi
  ephemeralAddress : s.regs.get .rdx = t.regs.get .rdx
  destinationAddress : s.regs.get .rcx = t.regs.get .rcx
  outputAddress : s.regs.get .r8 = t.regs.get .r8

theorem CopyPrefix.paired_next {oa ob : BorrowScope} {ea : Environment oa} {eb : Environment ob}
    {base : Val} {layout : LinkLayout} {la ra : Authority} {part : Piece}
    {originA originB atick btick anext bnext : Nat} {a b s t out next : Cpu}
    (left : CopyPrefix ea base layout la originA a part atick s)
    (right : CopyPrefix eb base layout ra originB b part btick t)
    (p : CopyStage ea base layout la part atick anext s out)
    (q : CopyStage eb base layout ra part btick bnext t next)
    (lar : ScopedAuthority oa la) (rar : ScopedAuthority ob ra)
    (liveA : a.ms = none) (liveB : b.ms = none)
    (pc : s.rip = t.rip) (same : PublicInput a b) :
    ∃ trace, CopyObserves ea base layout la part atick anext s out trace ∧
      CopyObserves eb base layout ra part btick bnext t next trace := by
  have ls := left.live liveA
  have lt := right.live liveB
  have sp : (execute part.setup s).regs.get .rsp = (execute part.setup t).regs.get .rsp :=
    (left.call_stack liveA).trans ((congrArg (· - 248#64) same.stack).trans (right.call_stack liveB).symm)
  have readyTrace : parentTrace part.setup s = parentTrace part.setup t := by
    cases part with
    | domain => cases left; cases right; exact entry_trace_public pc same.stack ls lt
    | challenge => exact copy_setup_trace_public .challenge pc ls lt
    | ephemeral => exact copy_setup_trace_public .ephemeral pc ls lt
    | destination => exact copy_setup_trace_public .destination pc ls lt
  have readyPC : (execute part.setup s).rip = (execute part.setup t).rip := by
    cases part with
    | domain => exact (entry_effect s ls).pc.trans ((congrArg (· + 0x2f#64) pc).trans (entry_effect t lt).pc.symm)
    | challenge =>
      exact (copy_setup_effect .challenge s ls).pc.trans
        ((congrArg (· + 11#64) pc).trans (copy_setup_effect .challenge t lt).pc.symm)
    | ephemeral =>
      exact (copy_setup_effect .ephemeral s ls).pc.trans
        ((congrArg (· + 11#64) pc).trans (copy_setup_effect .ephemeral t lt).pc.symm)
    | destination =>
      exact (copy_setup_effect .destination s ls).pc.trans
        ((congrArg (· + 11#64) pc).trans (copy_setup_effect .destination t lt).pc.symm)
  have pre : part.callTrace layout s = part.callTrace layout t := by
    simp only [Piece.callTrace, readyTrace, readyPC, sp]
  have sa : part.sourceAddress a = part.sourceAddress b := by
    cases part with
    | domain => exact congrArg (· - 0x1f8#64) same.pc
    | challenge => exact same.challengeAddress
    | ephemeral => exact same.ephemeralAddress
    | destination => exact same.destinationAddress
  have da : part.payloadAddress a = part.payloadAddress b := by simp only [Piece.payloadAddress, same.stack]
  obtain ⟨srcA, dstA, lenA, _, _, _⟩ := left.pointers liveA
  obtain ⟨srcB, dstB, lenB, _, _, _⟩ := right.pointers liveB
  have bytes : PublicEq (part.edge.enter layout base (execute part.setup s))
      (part.edge.enter layout base (execute part.setup t)) := by
    refine ⟨rfl, ?_, ?_, ?_, ?_, (part.return_slot layout base _).trans (part.return_slot layout base _).symm⟩
    · simpa only [Edge.enter, Regs.get_set_ne _ .rsp .rdi _ (by decide)] using dstA.trans (da.trans dstB.symm)
    · simpa only [Edge.enter, Regs.get_set_ne _ .rsp .rsi _ (by decide)] using srcA.trans (sa.trans srcB.symm)
    · simpa only [Edge.enter, Regs.get_set_ne _ .rsp .rdx _ (by decide)] using lenA.trans lenB.symm
    · simpa only [Edge.enter, Regs.get_set_same] using congrArg (· - 8#64) sp
  exact p.paired q lar rar pre bytes

end Discv5.IDSign.X86_64
