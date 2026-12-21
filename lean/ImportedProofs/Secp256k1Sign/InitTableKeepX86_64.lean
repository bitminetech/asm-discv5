import ImportedProofs.Secp256k1Sign.InitTableStepsX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 44000
set_option maxHeartbeats 3200000

variable {s t : Cpu} {f : Frame} {p : LeafPlan f} {g : TablePlan p} {a : Config}
    {e : Edge} {r : EntryLoan g e s} {tr : EntryTrace}

theorem EntryRun.resume (h : EntryRun r t tr) : After f e t := by
  exact entry_after h.pos h.entry h.run

theorem EntryRun.config (h : EntryRun r t tr) (cfg : Slice (byteView s.mem) f.config 152 a.byte) :
    Slice (byteView t.mem) f.config 152 a.byte :=
  fun i hi => (h.outside g.config r.config i hi).trans (cfg i hi)

theorem EntryRun.pool (h : EntryRun r t tr) (pool : Pool s.mem.read f.pool) :
    Pool t.mem.read f.pool :=
  fun i hi => (h.outside g.pool r.pool i hi).trans (pool i hi)

theorem EntryRun.labels {j : EntryLoan g .identity s} (h : EntryRun j t tr)
    (cfg : Slice (byteView s.mem) f.config 152 a.byte) (pool : Pool s.mem.read f.pool) :
    Slice (byteView (toPublic t).mem) f.config 152 a.byte ∧ Pool (toPublic t).mem.read f.pool := by
  obtain ⟨_,same,_⟩ := At.public_call h.resume
  rw [toPublic,same]
  exact ⟨h.config cfg,h.pool pool⟩

theorem EntryRun.endpoint {j : EntryLoan g .publicEntry s} (h : EntryRun j t tr)
    (cfg : Slice (byteView s.mem) f.config 152 a.byte) :
    Slice (byteView (toEndpoint t).mem) f.config 152 a.byte := by
  obtain ⟨_,same,_⟩ := At.endpoint_call h.resume
  rw [toEndpoint,same]
  exact h.config cfg

end Discv5.Init.X86_64
