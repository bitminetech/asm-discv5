import Proofs.Discv5DeriveKeysRISCV64CopyCall

namespace Discv5.DeriveKeys.RISCV64

open Crypto.RISCV64 (CPU reg_put reg_advance)
open Crypto.RISCV64.SailPort (RegisterMachine)
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Discv5.Copy.RISCV64 (Placement)

variable {s t u : CPU} {layout : LinkLayout} {piece : Piece}
  {mapping : TranslatedMemory} {p : Placement} {m out : RegisterMachine}

theorem CopyReady.resume (h : CopyReady piece s t) (valid : Layout s) {events}
    (run : CopyRun piece s ((copySetup piece).child layout s t) u mapping p m out events) :
    Copied piece s ((copySetup piece).child layout s t) u := by
  have site := h.site valid layout
  have kept := run.regs
  have regs (j : Crypto.RISCV64.Reg) :
      ((copySetup piece).child layout s t).reg j = (t.put 1 (t.pc + 4#64)).reg j := rfl
  have r19 := kept 19 (by decide)
  have r20 := kept 20 (by decide)
  have r21 := kept 21 (by decide)
  have r3 := kept 3 (by decide)
  have r4 := kept 4 (by decide)
  simp (config := {decide := true}) only [regs, reg_put, ↓reduceIte] at r19 r20 r21 r3 r4
  have active : Active s u := by
    refine ⟨run.stack, r19.trans h.active.challenge, r20.trans h.active.ids,
      r21.trans h.active.destination, ?_, ?_, r3.trans h.active.gp, r4.trans h.active.tp,
      site.forward.trans run.progress⟩
    · exact h.active.spillKeep _ run.payload.rest
    · intro p away
      exact (run.payload.outside p (fun hit => away (valid.copyInside piece _ hit))).trans
        (site.outside p away)
  exact ⟨active, run.pc, run.cursor, run.payload⟩

theorem CopyReady.before (h : CopyReady piece s t)
    (copy : Copied piece s ((copySetup piece).child layout s t) u) :
    Retains t.mem u.mem (workspace s) 0 piece.offset :=
  ((copySetup piece).retained layout h.active (by have := piece.fits; omega)).trans
    copy.payload.before

end Discv5.DeriveKeys.RISCV64
