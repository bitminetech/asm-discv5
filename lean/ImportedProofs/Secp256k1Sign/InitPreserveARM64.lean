import ImportedProofs.Secp256k1Sign.InitTailARM64

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.RecordBuild.Change (window)
open Discv5.Baseline (Address)

set_option maxRecDepth 42000
set_option maxHeartbeats 3000000

variable {s t : State} {f : Frame} {p : LeafPlan f} {a : Config} {q : Address} {n : Nat}

structure OutsideStage (_p : LeafPlan f) (q : Address) (n : Nat) : Prop where
  apart : ∀ i < n, ∀ j < 2096,
    id (q + BitVec.ofNat 64 i) ≠ id (f.stage + BitVec.ofNat 64 j)

theorem Staging.outside {g : ZeroLoan p .stage s} {tr}
    (h : Staging f s) (run : ZeroRun g 2096 t tr) (off : OutsideStage p q n) :
    ∀ i < n, window (runDecoded keyArgs t).mem.read8 q i = window s.mem.read8 q i := by
  have done : Zeroed 2096 (invoke p.link f .stage s) t tr := run
  have pos := done.after h.sitePC (g.entry h.sitePC)
  obtain ⟨_,keep,_⟩ := At.key_call pos
  rw [keep]
  have clear := done.2.2
  change Cleared 2096 id (invoke p.link f .stage s).mem.read8 t.mem.read8 (s.readReg64 .x0) at clear
  rw [h.dst] at clear
  intro i hi
  exact clear.frame _ (off.apart i hi)

theorem Staging.config {g : ZeroLoan p .stage s} {tr}
    (h : Staging f s) (run : ZeroRun g 2096 t tr) (off : OutsideStage p f.config 152)
    (data : Slice s.mem f.config 152 a.byte) :
    Slice (runDecoded keyArgs t).mem f.config 152 a.byte :=
  fun i hi => (h.outside run off i hi).trans (data i hi)

end Discv5.Init.ARM64
