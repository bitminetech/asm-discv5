import ImportedProofs.Secp256k1Sign.InitStartX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (window)
open Discv5.Imported.Secp256k1PublicKey.X86_64

set_option maxRecDepth 44000
set_option maxHeartbeats 3500000

variable {s u v : Cpu} {f : Frame} {p : LeafPlan f} {a : Config} {tr : StartTrace}
    {q : Address} {n : Nat}

structure OutsideKey (p : LeafPlan f) (q : Address) (n : Nat) : Prop where
  stage : OutsideStage p q n
  held : ∀ {t : Cpu} (r : KeyAccess p.link f t), KeyFence (p := p) r → KeyHeld (p := p) r q n

theorem Started.kept (h : Started p s u v a tr) (off : OutsideKey p q n) :
    ∀ i < n, window v.mem.read q i = window (startCPU s).mem.read q i := by
  obtain ⟨g,done⟩ := h.stage
  obtain ⟨r,fence,run⟩ := h.key
  intro i hi
  let b := q + BitVec.ofNat 64 i
  have kept : window (atKey u).mem.read q i = window (startCPU s).mem.read q i :=
    h.launch.stage.outside done off.stage i hi
  apply Eq.trans _ kept
  obtain ⟨prot,denied⟩ := off.held r fence i hi
  exact (run.ran.readOnly b prot denied).trans (h.site.sitePC.push_keeps (l := p.link) off.stage.link i hi)

theorem Started.config (h : Started p s u v a tr) (off : OutsideKey p f.config 152) :
    Slice (byteView v.mem) f.config 152 a.byte :=
  fun i hi => (h.kept off i hi).trans (h.launch.data i hi)

theorem Started.untouched (h : Started p s u v a tr) (off : OutsideKey p f.output stateSize)
    (apart : ∀ i < stateSize, Outside s (f.output + BitVec.ofNat 64 i)) :
    Untouched f v (resultBytes s s) := by
  intro i hi
  rw [resultBytes,h.launch.matchFrame]
  exact (h.kept off i hi).trans (h.launch.outside _ (apart i hi))

end Discv5.Init.X86_64
