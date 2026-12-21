import ImportedProofs.Secp256k1Sign.InitKeyKeepX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 46000
set_option maxHeartbeats 3800000
attribute [local irreducible] reference

variable {s u v : Cpu} {f : Frame} {p : LeafPlan f} {a : Config} {tr : StartTrace}

def rejectState (v : Cpu) := execute rejection (execute keyTest v)
def returned (v : Cpu) := execute leave v

structure Isolation (p : LeafPlan f) (s : Cpu) : Prop where
  config : OutsideKey p f.config 152
  output : OutsideKey p f.output stateSize
  apart : ∀ i < stateSize, Outside s (f.output + BitVec.ofNat 64 i)
  stack : OutsideKey p (Crypto.HMACSHA256.X86_64.savedBase s) 56

theorem Started.rejected (h : Started p s u v a tr) (isolation : Isolation p s)
    (bad : a.scalar = none) :
    Settled (frame s) (rejectState v) a (resultBytes s s) 2 ∧
    RecordBuild.X86_64.Saved s (rejectState v) := by
  have unchanged := h.untouched isolation.output isolation.apart
  have closed := Discv5.Init.X86_64.rejected h.result.pos h.result.result bad unchanged p.rejectPC p.leavePC
  have mem : (rejectState v).mem = v.mem :=
    (key_invalid h.result.pos h.result.result bad p.rejectPC p.leavePC).2
  refine ⟨by rw [h.launch.matchFrame]; exact closed,?_⟩
  intro i hi
  rw [mem]
  have kept := h.kept isolation.stack i hi
  unfold RecordBuild.Change.window startCPU at kept
  rw [(open_frame s h.launch.live).memory] at kept
  exact kept

theorem Started.invalid (h : Started p s u v a tr) (isolation : Isolation p s)
    (bad : a.scalar = none) (target : canonical (Discv5.IDVerify.X86_64.CallerABI.returnPC s) = true) :
    Result s (rejectState v) (returned (rejectState v)) a := by
  obtain ⟨closed,stack⟩ := h.rejected isolation bad
  exact closed.finish stack h.launch.live target

end Discv5.Init.X86_64
