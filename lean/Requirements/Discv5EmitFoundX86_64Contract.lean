import Requirements.Discv5EmitFoundX86_64Access
import Models.Discv5EmitFoundX86_64Native

namespace Discv5.EmitFound.X86_64
open X86 Discv5.Baseline

def publicCost (body : Access → Nat) (action : Discv5.Action.X86_64.Transcript → Nat)
    (copy : Discv5.Copy.X86_64.Observation → Nat) (trace : Transcript) : Nat :=
  (trace.body.map body).sum + action trace.action + (trace.idCopy.map copy).sum + (trace.copy.map copy).sum

def requirements : Discv5.Baseline.Requirements where
  image := image
  reference := ∀ g actual s t trace enr, Entry g actual s → Cache s enr → Completed s t trace → Result s t enr
  abi := ∀ g actual s t trace, Entry g actual s → Completed s t trace →
    t.ms = none ∧ t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧
    ∀ r : GPR, r ∈ [.rbx, .rbp, .r12, .r13, .r14, .r15] → t.regs.get r = s.regs.get r
  memorySafety := ∀ g actual s t trace, Entry g actual s → Completed s t trace →
    (∀ e ∈ trace.body, BodyGranted g s e) ∧ (∀ e ∈ trace.action.body, NestedActionGranted g s e) ∧
    (∀ e ∈ trace.action.child, NestedZeroGranted g s e) ∧
    (∀ e ∈ trace.idCopy, NestedCopyGranted g s e) ∧ (∀ e ∈ trace.copy, NestedCopyGranted g s e)
  termination := ∀ g actual s, Entry g actual s → ∃ t trace, Completed s t trace ∧ trace.length ≤ 1000 ∧
    NativeRun s.rip (continuation s) s trace.length t ∧
    (∀ u other, Completed s u other → u = t ∧ other = trace) ∧
    ∀ u n, NativeRun s.rip (continuation s) s n u →
      (∃ k, NativeRun s.rip (continuation s) u k t ∧ n + k = trace.length) ∧
      (n < trace.length → ∃ v, NativeStep s.rip u v)
  concurrency := ∀ g actual s u t trace enr, Entry g actual s → Entry g actual u → SamePublic s u → Reborrowed s u →
    Cache u enr → Completed s t trace → ∃ v, Completed u v trace ∧ Result u v enr
  publicTrace := ∀ g actual s u t v trace other, Entry g actual s → Entry g actual u → SamePublic s u →
    Completed s t trace → Completed u v other → trace = other
  disclosure := ∀ g actual s u t v trace other, Entry g actual s → Entry g actual u → SamePublic s u →
    Completed s t trace → Completed u v other → trace = other ∧
    (∀ a, ¬ LocalWrite s a → ¬ (actionBytes s).Contains a → ¬ (usedWord s).Contains a →
      t.mem.read a = s.mem.read a ∧ v.mem.read a = u.mem.read a)
  timing := ∀ body action copy g actual s u t v trace other, Entry g actual s → Entry g actual u → SamePublic s u →
    Completed s t trace → Completed u v other → publicCost body action copy trace = publicCost body action copy other
  effects := ∀ g actual s t trace, Entry g actual s → Completed s t trace →
    t.flags.df = s.flags.df ∧ t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧ t.oracle.bits = s.oracle.bits

end Discv5.EmitFound.X86_64
