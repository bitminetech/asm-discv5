import ImportedProofs.Secp256k1Verify.RISCV64.PointAddAdmission
import ImportedProofs.Secp256k1Verify.RISCV64.PointMulReplay
import ImportedProofs.Secp256k1PointAdd.RISCV64.Functional

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Discv5.Imported.Secp256k1PointAdd (Adds)
open Discv5.Imported.Secp256k1PointAdd.RISCV64 (Invocation ValueAt pointAt serial stepBound)
open Discv5.Imported.Secp256k1PointAffine.RISCV64
  (OctetAgreement view_octets view_rights limbs_octets replay_transport replay_frame write_event)

set_option maxRecDepth 18000
set_option maxHeartbeats 9500000

structure PointAddReturned (base : Addr) (u out : CPU) : Prop where
  pc : out.pc = base + 0x64a#64
  sp : out.reg 2 = u.reg 2
  saved : ∀ slot ∈ frameSlots, out.reg slot.register = (Site.sum.calledState u).reg slot.register
  platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = (Site.sum.calledState u).reg r
  result : Adds
    (pointAt (Site.sum.calledState u).mem (Secp256k1PointAdd.RISCV64.source (Site.sum.calledState u) .first).base)
    (pointAt (Site.sum.calledState u).mem (Secp256k1PointAdd.RISCV64.source (Site.sum.calledState u) .second).base)
    (pointAt out.mem (Secp256k1PointAdd.RISCV64.destination (Site.sum.calledState u)).base)
  reduced : Secp256k1PointMul.RISCV64.Reduced out.mem
    (Secp256k1PointAdd.RISCV64.destination (Site.sum.calledState u)).base
  frame : ∀ p, ¬ (Secp256k1PointAdd.RISCV64.stack (Site.sum.calledState u)).Contains p →
    ¬ (Secp256k1PointAdd.RISCV64.destination (Site.sum.calledState u)).Contains p →
    out.mem.cells p = u.mem.cells p

attribute [local irreducible] Site.calledState Secp256k1PointAdd.RISCV64.finishedAt

theorem CallableEntry.point_add_child {s u : CPU} {pre : List (List Access)} (c : CallableEntry s)
    (past : Replay (images s.pc) s pre u)
    (pc : u.pc = s.pc + BitVec.ofNat 64 Site.sum.argumentOffset) (sp : u.reg 2 = s.reg 2 - 944#64)
    (values : PointAddValues (sumBase s) (Site.sum.calledState u)) :
    ∃ out events, Replay (images s.pc) u events out ∧ PointAddReturned s.pc u out ∧
      events.length = 4 + stepBound ∧
      ∃ inv : Invocation (sumBase s), inv.cpu = sumView s (Site.sum.calledState u) ∧
        events = observations Site.sum.path u ++ Secp256k1PointAdd.RISCV64.trace inv.cpu := by
  let entry := Site.sum.calledState u
  obtain ⟨enter, arguments⟩ := c.geometry.linked_child_entry .sum past pc
  obtain ⟨inv, view⟩ := c.point_add_admission (past.append enter) sp arguments values
  have effect := serial inv
  let finish := Secp256k1PointAdd.RISCV64.finishedAt inv.cpu
  have same : OctetAgreement inv.cpu entry := view ▸ view_octets _ _
  obtain ⟨out, native, final⟩ := replay_transport effect.replay same (view ▸ view_rights _ _)
  have result := effect.output.adds
  have outPtr : (Secp256k1PointAdd.RISCV64.destination inv.cpu).base =
      (Secp256k1PointAdd.RISCV64.destination entry).base := agreed_reg same 10
  have firstPtr : (Secp256k1PointAdd.RISCV64.source inv.cpu .first).base =
      (Secp256k1PointAdd.RISCV64.source entry .first).base := agreed_reg same 11
  have secondPtr : (Secp256k1PointAdd.RISCV64.source inv.cpu .second).base =
      (Secp256k1PointAdd.RISCV64.source entry .second).base := agreed_reg same 12
  have initialPoint (p : Addr) : pointAt inv.cpu.mem p = pointAt entry.mem p := point_octets same p
  have finalPoint (p : Addr) : pointAt finish.mem p = pointAt out.mem p := point_octets final p
  rw [firstPtr, secondPtr, outPtr, initialPoint, initialPoint, finalPoint] at result
  have keep (r : Reg) (eq : finish.reg r = inv.cpu.reg r) : out.reg r = entry.reg r :=
    (agreed_reg final r).symm.trans (eq.trans (agreed_reg same r))
  refine ⟨out, _, enter.append (add_replay native), ⟨final.pc.symm.trans
    (effect.pc.trans ((agreed_reg same 1).trans arguments.link)),
    (keep _ effect.sp).trans arguments.stack, fun slot h => keep _ (effect.savedRegs slot h),
    fun r h => keep _ (effect.platform r h), result, ?_, ?_⟩, ?_, ⟨inv, view, rfl⟩⟩
  · have x := effect.output.x
    have y := effect.output.y
    have z := effect.output.z
    rw [outPtr] at x y z
    let dest := (Secp256k1PointAdd.RISCV64.destination entry).base
    have sameValue (p : Addr) : ValueAt out.mem p = ValueAt finish.mem p :=
      (congrArg Crypto.P256.ModAdd.Words.value (limbs_octets final.memory p)).symm
    exact ⟨(sameValue dest).trans_lt x, (sameValue (dest + 32#64)).trans_lt y,
      (sameValue (dest + 64#64)).trans_lt z⟩
  · intro p awayWork awayResult
    have unchanged := replay_frame native p (fun step member a seen writes => by
      have allowed := effect.replay.borrowed_accesses inv.permissions step member a seen
      have owned := allowed.2.1 p (write_event writes)
      rw [view] at owned
      exact owned.elim awayWork awayResult)
    exact unchanged.trans (congrArg (fun m : Crypto.RISCV64.Memory => m.cells p) arguments.memory)
  · rw [List.length_append, effect.steps]
    have obsLength (ops : List Crypto.X25519.Invert.RISCV64.Op) (x : CPU) :
        (observations ops x).length = ops.length := by
      induction ops generalizing x with
      | nil => rfl
      | cons first rest ih => simp only [observations, List.length_cons, ih]
    rw [obsLength]
    rfl

end Discv5.Imported.Secp256k1Verify.RISCV64
