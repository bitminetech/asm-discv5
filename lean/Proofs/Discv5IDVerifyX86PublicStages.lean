import Proofs.Discv5IDVerifyX86PublicVerifier

namespace Discv5.IDVerify.X86_64

open X86
open Crypto.Baseline (Authority BorrowScope)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment)
open Discv5.Copy.X86_64 (PublicEq)
open Discv5.Hash.X86_64 (SamePublic)

theorem CopyStage.paired {oa ob : BorrowScope} {ea : Environment oa} {eb : Environment ob}
    {base : Val} {layout : LinkLayout} {la ra : Authority} {part : Piece}
    {atick btick anext bnext : Nat} {s t out next : Cpu}
    (left : CopyStage ea base layout la part atick anext s out)
    (right : CopyStage eb base layout ra part btick bnext t next)
    (lar : ScopedAuthority oa la) (rar : ScopedAuthority ob ra)
    (setupEq : part.callTrace layout s = part.callTrace layout t)
    (same : PublicEq (part.edge.enter layout base (execute part.setup s))
      (part.edge.enter layout base (execute part.setup t))) :
    ∃ trace, CopyObserves ea base layout la part atick anext s out trace ∧
      CopyObserves eb base layout ra part btick bnext t next trace := by
  obtain ⟨m, events, prefixRun, ran, tick, counted, safe, g, serial, entry, done⟩ := left.executed
  obtain ⟨n, other, prefixRun', ran', tick', counted', safe', h, serial', entry', done'⟩ := right.executed
  have equal := (_root_.X86_64.discv5_copy.equal.publicTrace g h _ _ serial serial' events other
    entry entry' same done done').1
  subst other
  have reportA : CopyObserves ea base layout la part atick anext s out
      (linkedTrace (part.callTrace layout s) ++ copyTrace events) := by
    refine ⟨m, events, prefixRun, ran, rfl, ?_, ?_, ?_⟩
    · simpa only [linkedTrace, copyTrace, List.length_append, List.length_map, Nat.add_assoc] using tick
    · simp only [linkedTrace, copyTrace, List.length_append, List.length_map, counted, Nat.add_assoc]
    · exact combined_access (linked_trace_access (linked_schedule_access prefixRun lar)) (copy_trace_access safe)
  have reportB : CopyObserves eb base layout ra part btick bnext t next
      (linkedTrace (part.callTrace layout t) ++ copyTrace events) := by
    refine ⟨n, events, prefixRun', ran', rfl, ?_, ?_, ?_⟩
    · simpa only [linkedTrace, copyTrace, List.length_append, List.length_map, Nat.add_assoc] using tick'
    · simp only [linkedTrace, copyTrace, List.length_append, List.length_map, counted', Nat.add_assoc]
    · exact combined_access (linked_trace_access (linked_schedule_access prefixRun' rar)) (copy_trace_access safe')
  rw [← setupEq] at reportB
  exact ⟨_, reportA, reportB⟩

theorem HashObserves.same_trace {oa ob : BorrowScope} {ea : Environment oa} {eb : Environment ob}
    {base sha keccak : Val} {layout : LinkLayout} {la ra : Authority}
    {shaWord keccakWord : UInt32} {atick btick anext bnext : Nat} {s t out next : Cpu}
    {traceA traceB : List InstructionObservation}
    (left : HashObserves ea base layout la sha keccak shaWord keccakWord atick anext s out traceA)
    (right : HashObserves eb base layout ra sha keccak shaWord keccakWord btick bnext t next traceB)
    (setupEq : hashCallerTrace layout s = hashCallerTrace layout t)
    (same : let a := Edge.digest.enter layout base (execute digestSetup s)
      let b := Edge.digest.enter layout base (execute digestSetup t)
      a.regs.get .rdi = b.regs.get .rdi ∧ a.regs.get .rdx = b.regs.get .rdx ∧ a.regs.get .rsp = b.regs.get .rsp) :
    traceA = traceB := by
  obtain ⟨m, events, _, _, _, ran, link, rfl, _, _, zero, _, _⟩ := left
  obtain ⟨n, other, _, _, _, ran', link', rfl, _, _, zero', _, _⟩ := right
  have sameLayout : SamePublic ({Edge.digest.enter layout base (execute digestSetup s) with mem := m})
      ({Edge.digest.enter layout base (execute digestSetup t) with mem := n}) :=
    ⟨same.1, same.2.1, same.2.2, link.trans link'.symm, zero.trans zero'.symm⟩
  exact congrArg linkedTrace (congrArg₂ List.append setupEq (ran.sameTrace ran' sameLayout).2)

end Discv5.IDVerify.X86_64
