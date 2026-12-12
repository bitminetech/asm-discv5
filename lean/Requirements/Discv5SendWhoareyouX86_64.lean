import ImportedProofs.Discv5SendWhoareyouX86_64.PublicTrace

namespace Discv5.SendWhoareyou.X86_64

open X86 Crypto.Baseline Crypto.X86_64

/-- Native instruction charges depend on the public PC, width and architectural accesses. -/
def publicCost (charge : PublicEvent → Nat) (trace : List NativeEvent) : Nat :=
  (trace.map NativeEvent.publicView |>.map charge).sum

def requirements : Discv5.Baseline.Requirements where
  image := archiveTemplate.toList
  reference := ∀ p a actual s out c trace, LinkedTexts p → Entry p a actual s c →
    Serial p actual s out trace → publication s out c
  abi := ∀ p a actual s out c trace, LinkedTexts p → Entry p a actual s c →
    Serial p actual s out trace → Returned s out
  memorySafety := ∀ p a actual s c, LinkedTexts p → Entry p a actual s c →
    ∀ (env : Environment (p.scope s actual)) out trace, Complete p env s out trace →
      (∀ e ∈ trace, CallAccess (p.scope s actual) e.accesses) ∧
      ∀ e ∈ trace, ∀ tick state, ¬DataRace e.accesses (env.event tick state)
  termination := ∀ p a actual s c, LinkedTexts p → Entry p a actual s c →
    ∃ out trace, Serial p actual s out trace ∧ trace.length ≤ bound ∧
      ∀ other log, Serial p actual s other log → other = out ∧ log = trace
  concurrency := ∀ p a actual s serial c trace, LinkedTexts p → Entry p a actual s c →
    Serial p actual s serial trace → ∀ (env : Environment (p.scope s actual)),
    ∃ concurrent observed, Complete p env s concurrent observed ∧
      observed = trace ∧ concurrent = {serial with mem := concurrent.mem} ∧
      KeepsBorrowed (p.scope s actual) serial.mem.read concurrent.mem.read ∧ publication s concurrent c ∧
      ∀ other log, Complete p env s other log → other = concurrent ∧ log = observed
  publicTrace := ∀ p a b actual s t u v c d xs ys, LinkedTexts p → Entry p a actual s c →
    Entry p b actual t d → SamePublic s t → Serial p actual s u xs → Serial p actual t v ys →
      xs.map NativeEvent.publicView = ys.map NativeEvent.publicView
  disclosure := ∀ p a actual s out c trace, LinkedTexts p → Entry p a actual s c →
    Serial p actual s out trace → publication s out c ∧
      ∀ x, ¬(p.scope s actual).exclusive x → out.mem.read x = s.mem.read x
  timing := ∀ charge p a b actual s t u v c d xs ys, LinkedTexts p → Entry p a actual s c →
    Entry p b actual t d → SamePublic s t → Serial p actual s u xs → Serial p actual t v ys →
      publicCost charge xs = publicCost charge ys
  effects := ∀ p a actual s out c trace, LinkedTexts p → Entry p a actual s c →
    Serial p actual s out trace → PlatformEffects s out ∧
      ∀ e ∈ trace, (∀ x, ¬e.accesses.releases x) ∧ (∀ x, ¬e.accesses.changesProtection x)

end Discv5.SendWhoareyou.X86_64
