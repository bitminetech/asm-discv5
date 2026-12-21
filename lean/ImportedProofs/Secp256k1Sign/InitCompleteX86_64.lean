import ImportedProofs.Secp256k1Sign.InitTailKeepX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.RecordBuild.Change (window)

set_option maxRecDepth 48000
set_option maxHeartbeats 4300000
attribute [local irreducible] reference nodeId RecordBuild.reference RecordBuild.signature

variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {label : SeedLabel}
    {s t v : Cpu} {a b : Config} {d : Fn} {z : StageStates} {tr : StageTrace}

structure Resources (g : TablePlan p) (label : SeedLabel) (s : Cpu) (a : Config) : Prop where
  stage : StageAccess g label s a
  apart : OutsideOutput p f.slots savedSize

theorem Transaction.saved (h : Transaction g label s a d z v tr)
    (access : Resources g label s a) : RecordBuild.X86_64.Saved s v := by
  have frame := access.stage.front.launch.matchFrame
  have slot : f.slots = Crypto.HMACSHA256.X86_64.savedBase s := by
    rw [← frame]
    unfold Frame.slots Discv5.Init.X86_64.frame Crypto.HMACSHA256.X86_64.savedBase
    dsimp
    bv_omega
  have kept := h.run.slots access.stage.front (access.stage.slots _ _ _ _ _ _ _ h.run)
  have tail := h.tail.kept h.run.sign.signed.pos access.apart
  intro i hi
  have same := (tail i hi).trans (kept i hi)
  rw [slot] at same
  unfold window startCPU at same
  rw [(open_frame s access.stage.front.launch.live).memory] at same
  exact same

theorem Transaction.result (h : Transaction g label s a d z v tr)
    (access : Resources g label s a) : Result s v (returned v) a := by
  have ready := h.post
  rw [← access.stage.front.launch.matchFrame] at ready
  exact ready.finish (h.saved access) access.stage.front.launch.live access.stage.front.exit

inductive ChildTrace where
  | invalid (tr : StartTrace)
  | built (tr : StageTrace)

inductive ChildRun (g : TablePlan p) (label : SeedLabel) (s : Cpu) (a : Config) :
    Cpu → ChildTrace → Prop where
  | invalid {u v xs} (run : Refused p s a u v xs) : ChildRun g label s a (rejectState v) (.invalid xs)
  | built {d z v xs} (run : Transaction g label s a d z v xs) : ChildRun g label s a v (.built xs)

theorem ChildRun.result {xs} (h : ChildRun g label s a v xs) (access : Resources g label s a) :
    Result s v (returned v) a := by
  cases h with
  | invalid run => exact run.2.2
  | built run => exact run.result access

theorem Resources.pair (h : Resources g label s a) (k : Resources g label t b)
    (pub : Public a b) :
    ∃ u v xs, ChildRun g label s a u xs ∧ ChildRun g label t b v xs ∧
      Result s u (returned u) a ∧ Result t v (returned v) b := by
  rcases h.stage.pair k.stage pub with ⟨_,_,_,_,_,left,right⟩ | ⟨_,_,_,_,_,_,_,left,right⟩
  · exact ⟨_,_,_,.invalid left,.invalid right,left.2.2,right.2.2⟩
  · exact ⟨_,_,_,.built left,.built right,left.result h,right.result k⟩

theorem Resources.run (h : Resources g label s a) :
    ∃ u xs, ChildRun g label s a u xs ∧ Result s u (returned u) a := by
  obtain ⟨u,_,xs,run,_,out,_⟩ := h.pair h (Public.refl a)
  exact ⟨u,xs,run,out⟩

end Discv5.Init.X86_64
