import ImportedProofs.Secp256k1Sign.InitTransactionARM64

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (window)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 47000
set_option maxHeartbeats 3600000
attribute [local irreducible] reference nodeId

variable {f : Frame} {p : LeafPlan f} {s t : State} {a : Config} {q : Address} {n : Nat}

structure OutsideOutput (_p : LeafPlan f) (q : Address) (n : Nat) : Prop where
  front : ∀ i < n, ∀ j < 2096,
    id (q + BitVec.ofNat 64 i) ≠ id (f.output + BitVec.ofNat 64 j)
  tail : ∀ i < n, ∀ j < 243296,
    id (q + BitVec.ofNat 64 i) ≠ id (f.output + 2096 + BitVec.ofNat 64 j)

theorem Committing.outside {r : CopyLoan p .publish s} {tr}
    (h : Committing f s a) (run : CopyRun r 2096 t tr) (off : OutsideOutput p q n) :
    ∀ i < n, window (clearState t).mem.read8 q i = window s.mem.read8 q i := by
  have done : Copied 2096 (invoke p.link f .publish s) t tr := run
  obtain ⟨pos,last⟩ := done.after h.sitePC (r.entry h.sitePC)
  rw [h.dst,h.len] at last
  obtain ⟨_,mem,_⟩ := At.clear_call pos last
  rw [clearState,mem]
  have data := done.2.2
  change Transfer 2096 id (invoke p.link f .publish s).mem.read8 t.mem.read8 (s.readReg64 .x0) (s.readReg64 .x1) at data
  rw [h.dst] at data
  intro i hi
  have kept := data.frame _ (off.front i hi)
  exact kept

theorem Clearing.outside {r : ZeroLoan p .clear s} {tr}
    (h : Clearing f s a) (run : ZeroRun r 243296 t tr) (off : OutsideOutput p q n) :
    ∀ i < n, window (runDecoded ok t).mem.read8 q i = window s.mem.read8 q i := by
  have done : Zeroed 243296 (invoke p.link f .clear s) t tr := run
  have pos := done.after h.sitePC (r.entry h.sitePC)
  rw [(successful pos).2]
  have data := done.2.2
  change Cleared 243296 id (invoke p.link f .clear s).mem.read8 t.mem.read8 (s.readReg64 .x0) at data
  rw [h.dst] at data
  intro i hi
  have kept := data.frame _ (off.tail i hi)
  exact kept

theorem Tail.kept {tr} (h : Tail p s a t tr) (pos : After f .build s) (off : OutsideOutput p q n) :
    ∀ i < n, window t.mem.read8 q i = window s.mem.read8 q i := by
  obtain ⟨mem,ok,_⟩ := build_check pos
  cases h with
  | rollback bad => rw [mem]; exact fun _ _ => rfl
  | published good start copy move next zero fill =>
    obtain ⟨_,keep,_⟩ := (ok good).publish_call
    intro i hi
    rw [next.outside fill off i hi,start.outside move off i hi,publishState,keep,mem]

end Discv5.Init.ARM64
