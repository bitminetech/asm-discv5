import ImportedProofs.Secp256k1Sign.InitStartRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (window)
open Discv5.Imported.Secp256k1PublicKey.RISCV64

set_option maxRecDepth 44000
set_option maxHeartbeats 3500000

variable {s u v : CPU} {f : Frame} {p : LeafPlan f} {a : Config} {tr : StartTrace}
    {q : Address} {n : Nat}

structure OutsideKey (p : LeafPlan f) (q : Address) (n : Nat) : Prop where
  stage : OutsideStage p q n
  stack : ∀ i < n, ¬(⟨f.sp - 1392,1392⟩ : Crypto.Baseline.Region).Contains (q + BitVec.ofNat 64 i)
  destination : ∀ i < n, ¬(⟨f.stage + 32,33⟩ : Crypto.Baseline.Region).Contains (q + BitVec.ofNat 64 i)

theorem Started.kept (h : Started p s u v a tr) (off : OutsideKey p q n) :
    ∀ i < n, window v.mem.read8 q i = window (startCPU s).mem.read8 q i := by
  obtain ⟨g,done⟩ := h.stage
  obtain ⟨r,m,run⟩ := h.key
  intro i hi
  let b := q + BitVec.ofNat 64 i
  have kept : window (atKey u).mem.read8 q i = window (startCPU s).mem.read8 q i :=
    h.launch.stage.outside done off.stage i hi
  apply Eq.trans _ kept
  have sp : r.key.cpu.reg 2 = f.sp := by
    rw [r.entered]
    exact (h.site.sitePC.invoke_fixed (l := p.link)).stack
  have dst : r.key.cpu.reg 11 = f.stage + 32 := by
    rw [r.entered,← h.site.dst]
    simp (config := {decide := true}) [invoke,entryState,CPU.put,CPU.reg]
  have st : ¬ (fullStack r.key.cpu).Contains b := by rw [fullStack,sp]; exact off.stack i hi
  have de : ¬ (outputArea r.key.cpu).Contains b := by rw [outputArea,dst]; exact off.destination i hi
  have keep := Crypto.ARM64.Imported.read8_of_cell b (run.post.frame b st de)
  rw [r.entered] at keep
  simp (config := {decide := true}) only [invoke,entryState,CPU.put] at keep
  exact keep

theorem Started.config (h : Started p s u v a tr) (off : OutsideKey p f.config 152) :
    Slice v.mem f.config 152 a.byte :=
  fun i hi => (h.kept off i hi).trans (h.launch.data i hi)

theorem Started.untouched (h : Started p s u v a tr) (off : OutsideKey p f.output stateSize)
    (apart : ∀ i < stateSize, Outside s (f.output + BitVec.ofNat 64 i)) :
    Untouched f v (resultBytes s s) := by
  intro i hi
  rw [resultBytes,h.launch.matchFrame]
  exact (h.kept off i hi).trans (h.launch.outside _ (apart i hi))

end Discv5.Init.RISCV64
