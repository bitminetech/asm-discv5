import ImportedProofs.Secp256k1Verify.RISCV64.WrapperPublic

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access memoryEvent)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Baseline (CallAccess)
open Crypto.P256.ModPow.RISCV64 (run)
open Crypto.X25519.Invert.RISCV64 (observations)
open Secp256k1LiftX (ProjectivePoint liftX)
open Discv5.Imported.Secp256k1PointAffine.RISCV64
  (wrapper_public view_scoped view_octets view_rights replay_transport Sequence.public_trace)

private theorem reject_public {s t : CPU} (pc : s.pc = t.pc) :
    observations [reject] s = observations [reject] t := by
  change [[Access.fetch s.pc 4]] = [[Access.fetch t.pc 4]]
  rw [pc]

theorem SamePublic.reject_trace {s t : CPU} {left right : List (List Access)} (same : SamePublic s t)
    (h : CallableEntry s) (k : CallableEntry t) (one : RejectedTrace s left) (two : RejectedTrace t right) :
    left = right := by
  obtain ⟨a, x, p, first, statusA, rfl⟩ := one
  obtain ⟨b, y, q, second, statusB, rfl⟩ := two
  have aEffect := reject_effect a
  have bEffect := reject_effect b
  have pc : a.pc = b.pc := by rw [p.pc, q.pc, same.pc]
  have nextPC : (reject.step a).pc = (reject.step b).pc := by
    rw [aEffect.1, bEffect.1, statusA, statusB, pc]
  have sp : a.reg 2 = b.reg 2 := by rw [p.sp, q.sp, same.stack]
  have nextSP : (reject.step a).reg 2 = (reject.step b).reg 2 :=
    (congrArg (fun gprs => (CPU.mk 0 gprs a.mem).reg 2) aEffect.2.1).trans
      (sp.trans (congrArg (fun gprs => (CPU.mk 0 gprs b.mem).reg 2) bEffect.2.1).symm)
  rw [same.lift_trace h k p q first second, reject_public pc, leave_public nextPC nextSP]

end Discv5.Imported.Secp256k1Verify.RISCV64
