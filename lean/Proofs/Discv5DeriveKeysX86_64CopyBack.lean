import Proofs.Discv5DeriveKeysX86_64CopyRun

namespace Discv5.DeriveKeys.X86_64

open X86
open Crypto.X86_64 (byteView byteView_write64 read64_write64)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)
open Crypto.Baseline (Authority)

variable {s t u : Cpu} {layout : LinkLayout} {piece : Piece} {a : Authority}

theorem CopyReady.resume (h : CopyReady piece s t) (valid : Layout s) {events}
    (run : CopyRun piece s ((copySetup piece).child layout s t) u a events) :
    Copied piece s ((copySetup piece).child layout s t) u := by
  have site := h.site valid layout
  have kept := run.keptRegs
  have r0 : u.regs.get .r12 = t.regs.get .r12 := congrArg (fun v => v.regs.get .r12) kept
  have r1 : u.regs.get .r13 = t.regs.get .r13 := congrArg (fun v => v.regs.get .r13) kept
  have r2 : u.regs.get .r14 = t.regs.get .r14 := congrArg (fun v => v.regs.get .r14) kept
  have active : Active s u := by
    refine ⟨run.stack, r0.trans h.active.challenge, r1.trans h.active.ids,
      r2.trans h.active.destination, ?_, ?_, run.live, run.direction⟩
    · have saved := (copySetup piece).edge.saved layout s t h.active.stack h.active.spills
      apply saved.keep
      apply Retains.ofOutside (by decide)
      intro p low _
      exact run.payload.rest p (Nat.le_trans (by decide) low)
    · intro p away
      exact (run.payload.outside p (fun hit => away (valid.copyInside piece _ hit))).trans
        (site.outside p away)
  exact ⟨active, run.pc, run.cursor, run.payload⟩

theorem CopyReady.before (h : CopyReady piece s t)
    (copy : Copied piece s ((copySetup piece).child layout s t) u) :
    Retains (byteView t.mem) (byteView u.mem) (workspace s) 0 piece.offset :=
  ((copySetup piece).retained layout h.active (by have := piece.fits; omega)).trans
    copy.payload.before

end Discv5.DeriveKeys.X86_64
