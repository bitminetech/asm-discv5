import ImportedProofs.Secp256k1Sign.InitDecisionARM64
import ImportedProofs.Secp256k1Sign.InitCommit

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (Same StateBytes window)

set_option maxRecDepth 32000
set_option maxHeartbeats 2500000
attribute [local irreducible] reference

variable {l : LinkLayout} {f : Frame} {s t : State} {c : Config} {before : StateBytes}

structure Clearing (f : Frame) (t : State) (c : Config) : Prop where
  sitePC : At f t (site .clear)
  dst : t.readReg64 .x0 = f.output + 2096
  len : t.readReg64 .x1 = 243296
  data : Built c 0 (window t.mem.read8 f.output)

theorem Committing.copy {tr} (h : Committing f s c)
    (entry : Copy.ARM64.Entry (invoke l f .publish s))
    (done : Copied 2096 (invoke l f .publish s) t tr) :
    Clearing f (runDecoded clearArgs t) c := by
  obtain ⟨pos,last⟩ := done.after h.sitePC entry
  rw [h.dst,h.len] at last
  obtain ⟨atClear,mem,front,len⟩ := At.clear_call pos last
  refine ⟨atClear,front,len,?_⟩
  rw [mem]
  have moved := done.2.2
  change Transfer 2096 id (invoke l f .publish s).mem.read8 t.mem.read8 (s.readReg64 .x0) (s.readReg64 .x1) at moved
  rw [h.dst,h.src] at moved
  exact Transfer.commit h.data (fun _ _ => rfl) moved (fun _ _ => rfl)

theorem Clearing.zero {tr} (h : Clearing f s c)
    (entry : Zero.ARM64.Entry (invoke l f .clear s))
    (done : Zeroed 243296 (invoke l f .clear s) t tr) :
    Settled f (runDecoded ok t) c before 0 := by
  have pos := done.after h.sitePC entry
  obtain ⟨close,mem⟩ := successful pos
  refine ⟨close,?_⟩
  rw [mem]
  have clear := done.2.2
  change Cleared 243296 id (invoke l f .clear s).mem.read8 t.mem.read8 (s.readReg64 .x0) at clear
  rw [h.dst] at clear
  exact Cleared.complete h.data (fun _ _ => rfl) clear (apart_tail _) (fun _ _ => rfl)

end Discv5.Init.ARM64
