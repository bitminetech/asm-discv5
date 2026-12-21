import ImportedProofs.Secp256k1Sign.InitDigestRunRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (window)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 44000
set_option maxHeartbeats 3700000
attribute [local irreducible] reference

variable {s t u v : CPU} {f : Frame} {p : LeafPlan f} {a : Config} {tr : PointTrace}
    {q : Address} {n : Nat} {d : Fn}

theorem SecretSite.outside {g : CopyLoan p .secret s} {xs} (h : SecretSite f s d)
    (move : CopyRun g 32 u xs) (off : OutsideStage p q n) :
    ∀ i < n, window (atExpand u).mem.read8 q i = window s.mem.read8 q i := by
  obtain ⟨m,done,proj,rfl⟩ := move
  obtain ⟨_,pos,last⟩ := done.after h.sitePC g.view (g.entry h.sitePC)
  rw [h.dst,h.len] at last
  obtain ⟨_,keep,_⟩ := At.decompress_call pos last
  rw [atExpand,keep]
  have copied := done.2.2
  rw [Copy.RISCV64.pointer,incoming_dst g.view,h.dst] at copied
  intro i hi
  have sep := off.apart i hi
  rw [p.zeroMap,← p.copyMap] at sep
  have stable := copied.frame _ (fun j hj => sep j (by omega))
  unfold Copy.RISCV64.virtualMemory at stable
  rw [p.copyMap] at stable
  exact (proj.mapped.ram _ (off.visible i hi)).symm.trans
    (stable.trans (incoming_memory g.view _ (off.visible i hi)))

def OutsidePoint (p : LeafPlan f) (u : CPU) (q : Address) (n : Nat) :=
  ∀ i < n, let b := q + BitVec.ofNat 64 i
           ¬ (Discv5.Imported.Secp256k1Decompress.RISCV64.stack (invoke p.link f .decompress (atExpand u))).Contains b ∧
           ¬ (Discv5.Imported.Secp256k1Decompress.RISCV64.destination (invoke p.link f .decompress (atExpand u))).Contains b

theorem PointRun.kept (h : PointRun p s u v a d tr) (stage : OutsideStage p q n)
    (away : OutsidePoint p u q n) :
    ∀ i < n, window (atHash v).mem.read8 q i = window (atSecret s).mem.read8 q i := by
  obtain ⟨g,move⟩ := h.move
  obtain ⟨_,run⟩ := h.point
  obtain ⟨pos,_⟩ := run.toPost.resume h.site.sitePC h.site.dst
  obtain ⟨_,keep,_⟩ := At.hash_call pos
  rw [atHash,keep]
  intro i hi
  have prior := h.initial.outside move stage i hi
  obtain ⟨st,dst⟩ := away i hi
  have keep := Crypto.ARM64.Imported.read8_of_cell _ (run.frame _ st dst)
  rw [invoke_memory] at keep
  exact keep.trans prior

end Discv5.Init.RISCV64
