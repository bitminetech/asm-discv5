import ImportedProofs.Discv5ReseedRISCV64.Peer

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite NativeEffects applyPeer)

theorem peer_native_effects {layout : TranslatedMemory} {ordinary : Addr → Prop}
    (m : RegisterMachine) (peer : Option (PeerWrite layout ordinary)) :
    NativeEffects m (applyPeer m peer) := by
  cases peer <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- A caller prefix stops on first arrival at its return address. A scheduled
peer changes the ordinary physical RAM before each real Sail retirement. -/
inductive NativePrefix (layout : TranslatedMemory) (ordinary : Addr → Prop) (stop : Addr) :
    RegisterMachine → List (Option (PeerWrite layout ordinary)) →
    List instruction → RegisterMachine → Prop where
  | done (m) : NativePrefix layout ordinary stop m [] [] m
  | retire {m n out peer peers ast trace}
      (running : m.regs.get? .PC ≠ some stop)
      (step : stepScalar.run (applyPeer m peer) = .ok (some ast) n)
      (tail : NativePrefix layout ordinary stop n peers trace out) :
      NativePrefix layout ordinary stop m (peer :: peers) (ast :: trace) out

theorem NativePrefix.lengths {layout ordinary stop m peers trace out}
    (path : NativePrefix layout ordinary stop m peers trace out) : trace.length = peers.length := by
  induction path with
  | done => rfl
  | retire _ _ _ ih => simp [ih]

theorem NativePrefix.append {layout ordinary stop m n out head tail front back}
    (first : NativePrefix layout ordinary stop m head front n)
    (last : NativePrefix layout ordinary stop n tail back out) :
    NativePrefix layout ordinary stop m (head ++ tail) (front ++ back) out := by
  induction first with
  | done => exact last
  | retire running step _ ih => exact .retire running step (ih last)

theorem NativePrefix.split {layout ordinary stop m out head tail trace}
    (path : NativePrefix layout ordinary stop m (head ++ tail) trace out) :
    ∃ n first last, trace = first ++ last ∧
      NativePrefix layout ordinary stop m head first n ∧
      NativePrefix layout ordinary stop n tail last out := by
  induction head generalizing m trace with
  | nil => exact ⟨m, [], trace, rfl, .done _, path⟩
  | cons peer head ih =>
    cases path with
    | @retire m next out peer peers ast trace running step rest =>
      obtain ⟨n, first, last, whole, before, suffix⟩ := ih rest
      exact ⟨n, ast :: first, last, congrArg (ast :: ·) whole, .retire running step before, suffix⟩

theorem NativePrefix.deterministic {layout ordinary stop m left right peers instructions other}
    (first : NativePrefix layout ordinary stop m peers instructions left)
    (second : NativePrefix layout ordinary stop m peers other right) :
    instructions = other ∧ left = right := by
  induction first generalizing right other with
  | done =>
    cases second
    exact ⟨rfl, rfl⟩
  | @retire m n out peer peers ast trace _ step _ ih =>
    cases second with
    | @retire _ n' _ _ _ ast' trace' _ step' tail' =>
      rw [step] at step'
      cases step'
      obtain ⟨rfl, rfl⟩ := ih tail'
      exact ⟨rfl, rfl⟩

theorem NativePrefix.extend {layout ordinary stop m n out head tail front trace}
    (earlier : NativePrefix layout ordinary stop m head front n)
    (whole : NativePrefix layout ordinary stop m (head ++ tail) trace out) :
    ∃ rest, trace = front ++ rest ∧ NativePrefix layout ordinary stop n tail rest out := by
  obtain ⟨middle, start, rest, composed, first, next⟩ := whole.split
  obtain ⟨rfl, rfl⟩ := earlier.deterministic first
  exact ⟨rest, composed, next⟩

end Discv5.ChallengeNew.RISCV64
