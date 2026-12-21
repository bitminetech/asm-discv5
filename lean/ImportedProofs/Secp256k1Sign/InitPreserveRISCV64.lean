import ImportedProofs.Secp256k1Sign.InitTailRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64
open Discv5.RecordBuild.Change (window)
open Discv5.Baseline (Address)

set_option maxRecDepth 42000
set_option maxHeartbeats 3000000

variable {s t : CPU} {f : Frame} {p : LeafPlan f} {a : Config} {q : Address} {n : Nat}

structure OutsideStage (p : LeafPlan f) (q : Address) (n : Nat) : Prop where
  visible : Visible p.layout q n
  apart : ∀ i < n, ∀ j < 2096,
    p.zero.physical (q + BitVec.ofNat 64 i) ≠ p.zero.physical (f.stage + BitVec.ofNat 64 j)

theorem Staging.outside {g : ZeroLoan p .stage s} {tr}
    (h : Staging f s) (run : ZeroRun g 2096 t tr) (off : OutsideStage p q n) :
    ∀ i < n, window (evalArgs keyArgs t).mem.read8 q i = window s.mem.read8 q i := by
  obtain ⟨m,done,proj,rfl⟩ := run
  obtain ⟨_,pos⟩ := done.after h.sitePC g.view (g.entry h.sitePC)
  obtain ⟨_,keep,_⟩ := At.key_call pos
  rw [keep]
  have clear := done.2.2
  rw [StoreBE.RISCV64.pointer,incoming_dst g.view,h.dst] at clear
  intro i hi
  have stable := clear.frame _ (off.apart i hi)
  unfold StoreBE.RISCV64.virtualMemory at stable
  rw [p.zeroMap] at stable
  exact (proj.mapped.ram _ (off.visible i hi)).symm.trans
    (stable.trans (incoming_memory g.view _ (off.visible i hi)))

theorem Staging.config {g : ZeroLoan p .stage s} {tr}
    (h : Staging f s) (run : ZeroRun g 2096 t tr) (off : OutsideStage p f.config 152)
    (data : Slice s.mem f.config 152 a.byte) :
    Slice (evalArgs keyArgs t).mem f.config 152 a.byte :=
  fun i hi => (h.outside run off i hi).trans (data i hi)

end Discv5.Init.RISCV64
