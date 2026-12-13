import ImportedProofs.Secp256k1Verify.RISCV64.PointMulAdmission
import ImportedProofs.Secp256k1PointMul.RISCV64.Callable

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Discv5.Imported.Secp256k1PointMul.RISCV64 (Invocation CallableTrace Reduced
  pointAt scalarAt callable instructionCount)
open Discv5.Imported.Secp256k1PointMul (Accumulates)
open Discv5.Imported.Secp256k1PointAffine.RISCV64
  (OctetAgreement view_octets view_rights limbs_octets replay_transport replay_frame write_event)

set_option maxRecDepth 18000
set_option maxHeartbeats 9500000

theorem agreed_reg {s t : CPU} (same : OctetAgreement s t) (r : Reg) : s.reg r = t.reg r :=
  congrArg (fun regs => (CPU.mk 0 regs t.mem).reg r) same.registers

theorem point_octets {s t : CPU} (same : OctetAgreement s t) (p : Addr) :
    pointAt s.mem p = pointAt t.mem p := by
  change Secp256k1PointDouble.montgomeryPoint (Crypto.P256.ModAdd.RISCV64.readLimbs s.mem p).value
    (Crypto.P256.ModAdd.RISCV64.readLimbs s.mem (p + 32#64)).value
    (Crypto.P256.ModAdd.RISCV64.readLimbs s.mem (p + 64#64)).value = _
  rw [limbs_octets same.memory, limbs_octets same.memory, limbs_octets same.memory]
  rfl

structure PointMulReturned (site : Site) (base : Addr) (u out : CPU) : Prop where
  pc : out.pc = base + BitVec.ofNat 64 (site.offset + 4)
  sp : out.reg 2 = u.reg 2
  saved : ∀ slot ∈ frameSlots, out.reg slot.register = (site.calledState u).reg slot.register
  platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = (site.calledState u).reg r
  result : Accumulates
    (pointAt (site.calledState u).mem (Secp256k1PointMul.RISCV64.source (site.calledState u)).base)
    (scalarAt (site.calledState u))
    (pointAt out.mem (Secp256k1PointMul.RISCV64.destination (site.calledState u)).base)
  reduced : Reduced out.mem (Secp256k1PointMul.RISCV64.destination (site.calledState u)).base
  frame : ∀ p, ¬ (Secp256k1PointMul.RISCV64.stack (site.calledState u)).Contains p →
    ¬ (Secp256k1PointMul.RISCV64.destination (site.calledState u)).Contains p →
    out.mem.cells p = u.mem.cells p

attribute [local irreducible] Site.calledState

theorem CallableEntry.point_mul_child {s u : CPU} {pre : List (List Access)} (c : CallableEntry s)
    (site : Site) (kind : site.child = .scalar) (past : Replay (images s.pc) s pre u)
    (pc : u.pc = s.pc + BitVec.ofNat 64 site.argumentOffset) (sp : u.reg 2 = s.reg 2 - 944#64)
    (values : ScalarPointValues (scalarBase s) (site.calledState u)) :
    ∃ out events, Replay (images s.pc) u events out ∧ PointMulReturned site s.pc u out ∧
      events.length = 4 + instructionCount ∧
      ∃ (inv : Invocation (scalarBase s)) (inner : List (List Access)),
        inv.cpu = scalarView s (site.calledState u) ∧ CallableTrace inv inner ∧
        events = observations site.path u ++ inner := by
  let entry := site.calledState u
  obtain ⟨enter, arguments⟩ := c.geometry.linked_child_entry site past pc
  obtain ⟨inv, view⟩ := c.point_mul_admission site kind (past.append enter) sp arguments values
  obtain ⟨inner, serial, run, count, returned, schedule⟩ := callable inv
  have same : OctetAgreement inv.cpu entry := view ▸ view_octets _ _
  obtain ⟨out, native, final⟩ := replay_transport run same (view ▸ view_rights _ _)
  have result := returned.result
  have outPtr : (Secp256k1PointMul.RISCV64.destination inv.cpu).base =
      (Secp256k1PointMul.RISCV64.destination entry).base := agreed_reg same 10
  have inPtr : (Secp256k1PointMul.RISCV64.source inv.cpu).base =
      (Secp256k1PointMul.RISCV64.source entry).base := agreed_reg same 12
  have kPtr : (Secp256k1PointMul.RISCV64.scalar inv.cpu).base =
      (Secp256k1PointMul.RISCV64.scalar entry).base := agreed_reg same 11
  have kEq : scalarAt inv.cpu = scalarAt entry := by
    unfold scalarAt
    rw [kPtr]
    exact congrArg Crypto.P256.ModAdd.Words.value (limbs_octets same.memory _)
  rw [inPtr, outPtr, point_octets same, point_octets final, kEq] at result
  have keep (r : Reg) (eq : serial.reg r = inv.cpu.reg r) : out.reg r = entry.reg r :=
    (agreed_reg final r).symm.trans (eq.trans (agreed_reg same r))
  refine ⟨out, _, enter.append (multiply_replay native), ⟨final.pc.symm.trans
    (returned.pc.trans ((agreed_reg same 1).trans arguments.link)),
    (keep _ returned.sp).trans arguments.stack, fun slot h => keep _ (returned.saved slot h),
    fun r h => keep _ (returned.platform r h), result, ?_, ?_⟩, ?_, ⟨inv, inner, view, schedule, rfl⟩⟩
  · obtain ⟨x,y,z⟩ := returned.reduced
    rw [outPtr] at x y z
    let dest := (Secp256k1PointMul.RISCV64.destination entry).base
    have sameValue (p : Addr) : Secp256k1PointMul.RISCV64.ValueAt out.mem p =
        Secp256k1PointMul.RISCV64.ValueAt serial.mem p :=
      (congrArg Crypto.P256.ModAdd.Words.value (limbs_octets final.memory p)).symm
    exact ⟨(sameValue dest).trans_lt x, (sameValue (dest + 32#64)).trans_lt y,
      (sameValue (dest + 64#64)).trans_lt z⟩
  · intro p awayWork awayResult
    have unchanged := replay_frame native p (fun step member a seen writes => by
      have allowed := run.borrowed_accesses inv.permissions step member a seen
      have owned := allowed.2.1 p (write_event writes)
      rw [view] at owned
      exact owned.elim awayWork awayResult)
    exact unchanged.trans (congrArg (fun m : Crypto.RISCV64.Memory => m.cells p) arguments.memory)
  · rw [List.length_append, count]
    have obsLength (ops : List Crypto.X25519.Invert.RISCV64.Op) (x : CPU) :
        (observations ops x).length = ops.length := by
      induction ops generalizing x with
      | nil => rfl
      | cons first rest ih => simp only [observations, List.length_cons, ih]
    rw [obsLength]
    cases site <;> first | rfl | contradiction

end Discv5.Imported.Secp256k1Verify.RISCV64
