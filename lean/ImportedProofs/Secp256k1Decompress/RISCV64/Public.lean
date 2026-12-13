import ImportedProofs.Secp256k1Decompress.RISCV64.WrapperPublic

namespace Discv5.Imported.Secp256k1Decompress.RISCV64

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

private theorem SamePublic.reject_trace {s t : CPU} {left right : List (List Access)} (same : SamePublic s t)
    (h : CallableEntry s) (k : CallableEntry t) (one : RejectedTrace s left) (two : RejectedTrace t right) :
    left = right := by
  obtain ⟨a, x, p, first, statusA, rfl⟩ := one
  obtain ⟨b, y, q, second, statusB, rfl⟩ := two
  have aEffect := reject_effect a
  have bEffect := reject_effect b
  have pc : a.pc = b.pc := by rw [p.pc, q.pc, same.pc]
  have nextPC : (reject.step a).pc = (reject.step b).pc := by
    rw [aEffect.1, bEffect.1, statusA, statusB, pc]
  have sp : a.reg 2 = b.reg 2 := by rw [p.sp, q.sp, same.sp]
  have nextSP : (reject.step a).reg 2 = (reject.step b).reg 2 :=
    (congrArg (fun gprs => (CPU.mk 0 gprs a.mem).reg 2) aEffect.2.1).trans
      (sp.trans (congrArg (fun gprs => (CPU.mk 0 gprs b.mem).reg 2) bEffect.2.1).symm)
  rw [same.lift_trace h k p q first second, reject_public pc, leave_public nextPC nextSP]

private theorem SamePublic.affine_trace {s t : CPU} {left right : List (List Access)} (same : SamePublic s t)
    (h : CallableEntry s) (k : CallableEntry t) (one : AffineTrace s left) (two : AffineTrace t right) :
    left = right := by
  obtain ⟨a, x, c, stA, p, first, statusA, pointersA, rfl⟩ := one
  obtain ⟨b, y, d, stB, q, second, statusB, pointersB, rfl⟩ := two
  have aEffect := reject_effect a
  have bEffect := reject_effect b
  have pc : a.pc = b.pc := by rw [p.pc, q.pc, same.pc]
  have nextPC : (reject.step a).pc = (reject.step b).pc := by
    rw [aEffect.1, bEffect.1, statusA, statusB, pc]
  have sp : a.reg 2 = b.reg 2 := by rw [p.sp, q.sp, same.sp]
  have nextSP : (reject.step a).reg 2 = (reject.step b).reg 2 :=
    (congrArg (fun gprs => (CPU.mk 0 gprs a.mem).reg 2) aEffect.2.1).trans
      (sp.trans (congrArg (fun gprs => (CPU.mk 0 gprs b.mem).reg 2) bEffect.2.1).symm)
  have aEntry := affine_pointers p statusA
  have bEntry := affine_pointers q statusB
  have shared : Secp256k1PointAffine.RISCV64.SamePublic (affineEntry a) (affineEntry b) := by
    constructor
    · rw [aEntry.pc, bEntry.pc, same.pc]
    · rw [aEntry.sp, bEntry.sp, same.sp]
    · rw [aEntry.xy, bEntry.xy, same.sp]
    · rw [aEntry.point, bEntry.point, same.sp]
    · rw [aEntry.lr, bEntry.lr, same.pc]
  rw [same.lift_trace h k p q first second, reject_public pc, affine_public nextPC nextSP,
    Sequence.public_trace c.scoped d.scoped pointersA pointersB (wrapper_public shared)]

private theorem SamePublic.accept_trace {s t : CPU} {point : ProjectivePoint}
    {left right : List (List Access)} (same : SamePublic s t) (h : CallableEntry s) (k : CallableEntry t)
    (one : AcceptedTrace s point left) (two : AcceptedTrace t point right) : left = right := by
  obtain ⟨a, x, p, first, rfl⟩ := one
  obtain ⟨b, y, q, second, rfl⟩ := two
  have pc : a.pc = b.pc := by rw [p.pc, q.pc, same.pc]
  have sp : a.reg 2 = b.reg 2 := by rw [p.sp, q.sp, same.sp]
  have output : a.reg 18 = b.reg 18 := by rw [p.output, q.output, same.destination]
  have pubA := publish_effect a
  have pubB := publish_effect b
  rw [same.affine_trace h k first second, publish_public pc sp output,
    leave_public (pubA.pc.trans ((congrArg (· + 530#64) pc).trans pubB.pc.symm))
      (pubA.sp.trans (sp.trans pubB.sp.symm))]

private theorem SamePublic.work {s t : CPU} (same : SamePublic s t) (h : CallableEntry s) (k : CallableEntry t) :
    ∃ steps outA outB, Replay (images s.pc) s steps outA ∧ Replay (images t.pc) t steps outB ∧
      outA.pc = s.reg 1 ∧ outB.pc = t.reg 1 := by
  have input : liftX (inputTag s) (inputX s) = liftX (inputTag t) (inputX t) := by
    rw [same.tag, same.coordinate]
  cases mode : liftX (inputTag s) (inputX s) with
  | none =>
    obtain ⟨a, x, p, aResult, _, first⟩ := h.geometry.rejected_call h.constants h.lift_fetch mode
    obtain ⟨b, y, q, bResult, _, second⟩ := k.geometry.rejected_call k.constants k.lift_fetch (input.symm.trans mode)
    rw [← same.reject_trace h k first second] at q
    exact ⟨x, a, b, p, q, aResult.pc, bResult.pc⟩
  | some point =>
    obtain ⟨a, x, p, aResult, _, first⟩ := h.geometry.accept h.constants h.inverseExponent h.lift_fetch h.affine_fetch mode
    obtain ⟨b, y, q, bResult, _, second⟩ :=
      k.geometry.accept k.constants k.inverseExponent k.lift_fetch k.affine_fetch (input.symm.trans mode)
    rw [← same.accept_trace h k first second] at q
    exact ⟨x, a, b, p, q, aResult.pc, bResult.pc⟩

theorem SamePublic.serial {s t : CPU} (same : SamePublic s t) (h : CallableEntry s) (k : CallableEntry t) :
    ∃ steps outA outB, Replay (images s.pc) s steps outA ∧ Replay (images t.pc) t steps outB ∧
      outA.pc = s.reg 1 ∧ outB.pc = t.reg 1 ∧
      (∀ e ∈ steps, ∀ a ∈ e, CallAccess (scope s) (memoryEvent a)) ∧
      (∀ e ∈ steps, ∀ a ∈ e, CallAccess (scope t) (memoryEvent a)) := by
  obtain ⟨steps, a, b, pathA, pathB, pcA, pcB⟩ := same.in_view.work h.in_view k.in_view
  obtain ⟨u, p, sameA⟩ := replay_transport pathA (view_octets (scope s) s) (view_rights (scope s) s)
  obtain ⟨v, q, sameB⟩ := replay_transport pathB (view_octets (scope t) t) (view_rights (scope t) t)
  exact ⟨steps, u, v, p, q, sameA.pc.symm.trans pcA, sameB.pc.symm.trans pcB,
    pathA.borrowed_accesses (view_scoped _ _), pathB.borrowed_accesses (view_scoped _ _)⟩

end Discv5.Imported.Secp256k1Decompress.RISCV64
