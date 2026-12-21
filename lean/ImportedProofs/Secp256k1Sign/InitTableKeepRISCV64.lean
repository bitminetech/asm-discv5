import ImportedProofs.Secp256k1Sign.InitTableStepsRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64

set_option maxRecDepth 44000
set_option maxHeartbeats 3200000

variable {s t : CPU} {f : Frame} {p : LeafPlan f} {g : TablePlan p} {a : Config}
    {e : Edge} {r : EntryLoan g e s} {tr : EntryTrace}

theorem EntryRun.resume (h : EntryRun r t tr) : After f e t := by
  obtain ⟨m,done,proj,rfl⟩ := h.run
  exact entry_after h.pos r.view proj.mapped h.entry done

theorem EntryRun.config (h : EntryRun r t tr) (cfg : Slice s.mem f.config 152 a.byte) :
    Slice t.mem f.config 152 a.byte :=
  fun i hi => (h.outside g.config r.config i hi).trans (cfg i hi)

theorem EntryRun.pool (h : EntryRun r t tr) (pool : Pool s.mem.read8 f.pool) :
    Pool t.mem.read8 f.pool :=
  fun i hi => (h.outside g.pool r.pool i hi).trans (pool i hi)

theorem EntryRun.labels {j : EntryLoan g .identity s} (h : EntryRun j t tr)
    (cfg : Slice s.mem f.config 152 a.byte) (pool : Pool s.mem.read8 f.pool) :
    Slice (toPublic t).mem f.config 152 a.byte ∧ Pool (toPublic t).mem.read8 f.pool := by
  obtain ⟨_,same,_⟩ := At.public_call h.resume
  rw [toPublic,same]
  exact ⟨h.config cfg,h.pool pool⟩

theorem EntryRun.endpoint {j : EntryLoan g .publicEntry s} (h : EntryRun j t tr)
    (cfg : Slice s.mem f.config 152 a.byte) :
    Slice (toEndpoint t).mem f.config 152 a.byte := by
  obtain ⟨_,same,_⟩ := At.endpoint_call h.resume
  rw [toEndpoint,same]
  exact h.config cfg

end Discv5.Init.RISCV64
