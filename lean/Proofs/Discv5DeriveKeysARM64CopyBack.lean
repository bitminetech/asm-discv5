import Proofs.Discv5DeriveKeysARM64CopyRun

namespace Discv5.DeriveKeys.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {s t u : State} {layout : LinkLayout} {piece : Piece}

theorem CopyReady.resume (h : CopyReady piece s t) (valid : Layout s) {events}
    (run : CopyRun piece s ((copySetup piece).child layout s t) u events) :
    Copied piece s ((copySetup piece).child layout s t) u := by
  have site := h.site valid layout
  have kept := run.keptRegs
  have r0 : u.readReg64 .x21 = t.readReg64 .x21 := congrArg (fun v => v.readReg64 .x21) kept
  have r1 : u.readReg64 .x22 = t.readReg64 .x22 := congrArg (fun v => v.readReg64 .x22) kept
  have r2 : u.readReg64 .x23 = t.readReg64 .x23 := congrArg (fun v => v.readReg64 .x23) kept
  have active : Active s u := by
    refine ⟨run.stack, r0.trans h.active.challenge, r1.trans h.active.ids,
      r2.trans h.active.destination, ?_, ?_, run.run.2.2, site.forward.trans run.progress⟩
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

end Discv5.DeriveKeys.ARM64
