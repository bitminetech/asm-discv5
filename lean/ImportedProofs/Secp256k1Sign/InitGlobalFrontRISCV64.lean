import ImportedProofs.Secp256k1Sign.InitTailKeepRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.RecordChange.RISCV64 (Projected projection)

set_option maxRecDepth 45000
set_option maxHeartbeats 4000000
attribute [local irreducible] reference nodeId RecordBuild.reference RecordBuild.signature

variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {label : SeedLabel} {a : Config} {d : Fn}
    {s t u v : CPU} {e : Edge}

def Globals (s t : CPU) := ∀ j : Reg, j = 3 ∨ j = 4 → t.reg j = s.reg j

theorem Globals.trans (one : Globals s t) (two : Globals t u) : Globals s u :=
  fun j r => (two j r).trans (one j r)

theorem invoke_globals (s : CPU) (f : Frame) (l : LinkLayout) (e : Edge) :
    Globals s (invoke l f e s) := by
  intro j h
  rcases h with rfl | rfl <;> simp (config := {decide := true}) [invoke,entryState,CPU.put,CPU.reg]

theorem projected_globals {layout ordinary m n} {l : LinkLayout}
    (h : Projected layout ordinary m n (invoke l f e s)) :
    Globals s (projection layout n (invoke l f e s)) := by
  apply (invoke_globals s f l e).trans
  intro j r
  rcases r with rfl | rfl
  · exact h.gp
  · exact h.tp

theorem CopyRun.globals {r : CopyLoan p e s} {len tr} (h : CopyRun r len t tr) :
    Globals s t := by
  obtain ⟨_,_,proj,rfl⟩ := h
  exact projected_globals proj

theorem ZeroRun.globals {r : ZeroLoan p e s} {len tr} (h : ZeroRun r len t tr) :
    Globals s t := by
  obtain ⟨_,_,proj,rfl⟩ := h
  exact projected_globals proj

theorem Globals.localOps (s : CPU) (ops : List Instruction)
    (gp : ops.all (preserves 3)) (tp : ops.all (preserves 4)) :
    Globals s (evalArgs ops s) := by
  intro j r
  apply block_keeps
  rcases r with rfl | rfl
  · exact gp
  · exact tp

theorem PointRun.globals {tr} (h : PointRun p s u v a d tr) : Globals s (atHash v) := by
  obtain ⟨_,move⟩ := h.move
  obtain ⟨_,run⟩ := h.point
  have first : Globals s (atSecret s) :=
    (Globals.localOps s keyTest (by decide) (by decide)).trans
      (Globals.localOps _ copyArgs (by decide) (by decide))
  have next := (first.trans move.globals).trans (Globals.localOps u decompressArgs (by decide) (by decide))
  have finish : Globals (invoke p.link f .decompress (atExpand u)) v := run.platform
  exact ((next.trans (invoke_globals _ f p.link .decompress)).trans finish).trans
    (Globals.localOps v hashArgs (by decide) (by decide))

theorem DigestRun.globals {tr} (h : DigestRun p s t a d tr) : Globals s t := by
  obtain ⟨r,m,done⟩ := h.call
  have post := done.2.2.2.2.2.1
  apply (invoke_globals s f p.link .hash).trans
  intro j r
  rcases r with rfl | rfl
  · exact post.gp
  · exact post.tp

theorem SeedRun.globals {tr} (h : SeedRun p label s t a d tr) : Globals s (atIdentity t) := by
  obtain ⟨r,m,done⟩ := h.call
  have first : Globals s t := (invoke_globals s f p.link .reseed).trans done.globals
  exact (first.trans (Globals.localOps t timers (by decide) (by decide))).trans
    (Globals.localOps _ identityArgs (by decide) (by decide))

theorem Front.globals {z tr} (h : Front p label s a d z tr) (access : FrontAccess p label s a) :
    Globals s (atIdentity z.seed) := by
  have env := access.entropy _ _ _ h.first _ _ _ _ h.point
  have input := h.point.ready_limits h.entropy.hash env.stage env.separate
  have pos := h.entropy.hash.post.pos
  have limited := limits_effect z.hash (c := a) (by rw [pos.config,pos.stage];exact input)
  have middle : Globals z.hash (atSeed z.hash a) := by
    intro j r
    rcases r with rfl | rfl <;> apply limited.kept <;> decide
  have first : Globals s z.key := h.first.globals
  exact (((first.trans h.point.globals).trans h.entropy.hash.globals).trans middle).trans
    h.entropy.seed.globals

end Discv5.Init.RISCV64
