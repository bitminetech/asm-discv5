import ImportedProofs.Secp256k1Sign.InitKeyKeepARM64

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 46000
set_option maxHeartbeats 3800000
attribute [local irreducible] reference

variable {s u v : State} {f : Frame} {p : LeafPlan f} {a : Config} {tr : StartTrace}

def rejectState (v : State) := runDecoded keyTest v
def returned (v : State) := runDecoded leave v

structure Isolation (p : LeafPlan f) (s : State) : Prop where
  config : OutsideKey p f.config 152
  output : OutsideKey p f.output stateSize
  apart : ∀ i < stateSize, Outside s (f.output + BitVec.ofNat 64 i)
  stack : OutsideKey p (s.sp - 96) 96

theorem Started.rejected (h : Started p s u v a tr) (isolation : Isolation p s)
    (bad : a.scalar = none) :
    Settled (frame s) (rejectState v) a (resultBytes s s) 2 ∧
    RecordChange.ARM64.StackSaved s (rejectState v) := by
  have unchanged := h.untouched isolation.output isolation.apart
  have closed := Discv5.Init.ARM64.rejected h.result.pos h.result.result bad unchanged
  have mem : (rejectState v).mem = v.mem :=
    (key_invalid h.result.pos h.result.result bad).2
  refine ⟨by rw [h.launch.matchFrame]; exact closed,?_⟩
  intro i hi
  rw [mem]
  have kept := h.kept isolation.stack i hi
  unfold RecordBuild.Change.window startCPU at kept
  rw [(open_frame s h.launch.save).memory] at kept
  exact kept

theorem Started.invalid (h : Started p s u v a tr) (isolation : Isolation p s)
    (bad : a.scalar = none) (access : ExitAccess (rejectState v)) :
    Result s (rejectState v) (returned (rejectState v)) a := by
  obtain ⟨closed,stack⟩ := h.rejected isolation bad
  exact closed.finish stack access

end Discv5.Init.ARM64
