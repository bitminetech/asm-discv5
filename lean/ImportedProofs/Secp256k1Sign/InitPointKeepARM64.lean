import ImportedProofs.Secp256k1Sign.InitDigestRunARM64

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (window)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 44000
set_option maxHeartbeats 3700000
attribute [local irreducible] reference

variable {s t u v : State} {f : Frame} {p : LeafPlan f} {a : Config} {tr : PointTrace}
    {q : Address} {n : Nat} {d : Fn}

theorem SecretSite.outside {g : CopyLoan p .secret s} {xs} (h : SecretSite f s d)
    (move : CopyRun g 32 u xs) (off : OutsideStage p q n) :
    ∀ i < n, window (atExpand u).mem.read8 q i = window s.mem.read8 q i := by
  have done : Copied 32 (invoke p.link f .secret s) u xs := move
  obtain ⟨pos,last⟩ := done.after h.sitePC (g.entry h.sitePC)
  rw [h.dst,h.len] at last
  obtain ⟨_,keep,_⟩ := At.decompress_call pos last
  rw [atExpand,keep]
  have copied := done.2.2
  change Transfer 32 id (invoke p.link f .secret s).mem.read8 u.mem.read8 (s.readReg64 .x0) (s.readReg64 .x1) at copied
  rw [h.dst] at copied
  intro i hi
  have stable := copied.frame _ (fun j hj => off.apart i hi j (by omega))
  exact stable

def OutsidePoint (p : LeafPlan f) (u : State) (q : Address) (n : Nat) :=
  ∀ i < n, let b := q + BitVec.ofNat 64 i
           ¬ (Discv5.Imported.Secp256k1Decompress.ARM64.stack (invoke p.link f .decompress (atExpand u))).Contains b ∧
           ¬ (Discv5.Imported.Secp256k1Decompress.ARM64.output (invoke p.link f .decompress (atExpand u))).Contains b

theorem PointRun.kept (h : PointRun p s u v a d tr) (stage : OutsideStage p q n)
    (away : OutsidePoint p u q n) :
    ∀ i < n, window (atHash v).mem.read8 q i = window (atSecret s).mem.read8 q i := by
  obtain ⟨g,move⟩ := h.move
  obtain ⟨auth,_,run⟩ := h.point
  obtain ⟨pos,_⟩ := run.resume h.site.sitePC h.site.dst
  obtain ⟨_,keep,_⟩ := At.hash_call pos
  rw [atHash,keep]
  intro i hi
  have prior := h.initial.outside move stage i hi
  obtain ⟨st,dst⟩ := away i hi
  exact (Crypto.ARM64.Imported.read8_of_cell _ (run.post.outside _ st dst)).trans prior

end Discv5.Init.ARM64
