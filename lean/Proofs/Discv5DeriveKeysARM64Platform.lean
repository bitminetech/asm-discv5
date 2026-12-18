import Proofs.Discv5DeriveKeysARM64Resident

namespace Discv5.DeriveKeys.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.AES128CTR.ARM64 (RegisterFrame preservesRegisters instruction_register_frame)
open Crypto.P256.ModPow.ARM64 (SystemFrame keepPlatformRegister)

set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {s t u : State} {layout : LinkLayout} {h : Resources layout s}

theorem local_platform (ops : List Instr) (s : State)
    (safe : ops.all (preservesRegisters keepPlatformRegister) = true) :
    SystemFrame s (runDecoded ops s) := by
  induction ops generalizing s with
  | nil => exact RegisterFrame.refl _ _
  | cons i tail ih =>
    obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp safe
    exact (instruction_register_frame _ _ _ first).trans (ih _ rest)

theorem Setup.platform (layout : LinkLayout) (s u : State) (b : Setup) :
    SystemFrame u (b.child layout s (b.prepare u)) :=
  (local_platform b.code u (by cases b <;> decide +kernel)).trans
    (call_platform layout s.pc b.edge (b.prepare u))

theorem Transfer.platform {piece : Piece} {events}
    (move : Transfer layout piece s t u events) : SystemFrame t u := by
  apply ((copySetup piece).platform layout s t).trans
  have saved := move.native.keptRegs
  have vec := congrArg State.vregs saved
  have fpsr := congrArg State.fpsr saved
  have tls := congrArg State.tpidrEl0 saved
  refine ⟨?_, vec, fpsr, tls⟩
  intro r keep
  have eq : r = 18#5 := BitVec.eq_of_toNat_eq (beq_iff_eq.mp keep)
  subst r
  have reg := congrArg (fun v => v.readReg64 .x18) saved
  exact reg

theorem Success.platform (y : Success h t) (text : Text.Resident layout s s.mem) :
    SystemFrame (statusRoute t) (runDecoded leave (successTail y.final)) := by
  have e := y.extractReady.dispatch h.geometry layout
  have f := y.expandReady.dispatch h.geometry layout
  have extract := (text.loan h.grants e.toLoan).hash y.extractRun.run
  have expand := (text.loan h.grants f.toLoan).hash y.expandRun.run
  have keyed := (y.saltMove.platform.trans (Setup.extract.platform layout s y.afterSalt)).trans extract
  have info := (keyed.trans y.labelMove.platform).trans y.idMove.platform
  have hkdf := (info.trans (Setup.expand.platform layout s y.afterIDs)).trans expand
  have write := local_platform publishCode y.final (by decide +kernel)
  exact (hkdf.trans write).trans (local_platform leave (successTail y.final) (by decide +kernel))

theorem Sequence.platform (m : Sequence h t) (text : Text.Resident layout s s.mem) :
    SystemFrame s t := by
  have head := (local_platform entryCode s (by decide +kernel)).trans
    (call_platform layout s.pc .ecdh (opening s))
  have test := local_platform testCode m.returned (by decide +kernel)
  rw [test_effect] at test
  have step := local_platform [statusBranch] (afterTest m.returned) (by decide +kernel)
  rw [route_effect] at step
  have body := ((head.trans m.ecdh.platform).trans test).trans step
  apply body.trans
  cases m.route with
  | reject _ _ _ eq =>
    exact Eq.mpr (congrArg (SystemFrame _) eq) (local_platform leave _ (by decide +kernel))
  | publish y eq =>
    exact Eq.mpr (congrArg (SystemFrame _) eq) (y.platform text)

end Discv5.DeriveKeys.ARM64
