import ImportedProofs.Secp256k1Sign.InitStartARM64

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (window)
open Crypto.Secp256k1.PublicKey.ARM64 (borrowScope)

set_option maxRecDepth 44000
set_option maxHeartbeats 3500000

variable {s u v : State} {f : Frame} {p : LeafPlan f} {a : Config} {tr : StartTrace}
    {q : Address} {n : Nat}

structure OutsideKey (p : LeafPlan f) (q : Address) (n : Nat) : Prop where
  stage : OutsideStage p q n
  stack : ∀ i < n, ¬(Crypto.HMACSHA256.stackRegion f.sp 1312).Contains (q + BitVec.ofNat 64 i)
  destination : ∀ i < n, ¬(⟨f.stage + 32,33⟩ : Crypto.Baseline.Region).Contains (q + BitVec.ofNat 64 i)

theorem Started.kept (h : Started p s u v a tr) (off : OutsideKey p q n) :
    ∀ i < n, window v.mem.read8 q i = window (startCPU s).mem.read8 q i := by
  obtain ⟨g,done⟩ := h.stage
  obtain ⟨r,_,run⟩ := h.key
  intro i hi
  let b := q + BitVec.ofNat 64 i
  have kept : window (atKey u).mem.read8 q i = window (startCPU s).mem.read8 q i :=
    h.launch.stage.outside done off.stage i hi
  apply Eq.trans _ kept
  apply read8_of_cell b
  apply run.frame
  change ¬ ((Crypto.HMACSHA256.stackRegion (atKey u).sp 1312).Contains b ∨
    (⟨(atKey u).readReg64 .x1,33⟩ : Crypto.Baseline.Region).Contains b)
  rw [h.site.sitePC.stack,h.site.dst]
  exact not_or.mpr ⟨off.stack i hi,off.destination i hi⟩

theorem Started.config (h : Started p s u v a tr) (off : OutsideKey p f.config 152) :
    Slice v.mem f.config 152 a.byte :=
  fun i hi => (h.kept off i hi).trans (h.launch.data i hi)

theorem Started.untouched (h : Started p s u v a tr) (off : OutsideKey p f.output stateSize)
    (apart : ∀ i < stateSize, Outside s (f.output + BitVec.ofNat 64 i)) :
    Untouched f v (resultBytes s s) := by
  intro i hi
  rw [resultBytes,h.launch.matchFrame]
  exact (h.kept off i hi).trans (h.launch.outside _ (apart i hi))

end Discv5.Init.ARM64
