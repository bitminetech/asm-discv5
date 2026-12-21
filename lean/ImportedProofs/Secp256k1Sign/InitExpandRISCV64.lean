import ImportedProofs.Secp256k1Sign.InitEncoded
import ImportedProofs.Secp256k1Decompress.RISCV64.Baseline

namespace Discv5.Init.RISCV64.Expand

open Crypto.RISCV64 (CPU Addr Reg Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Baseline (CallAccess)
open Crypto.HMACSHA256.RISCV64 (frameSlot within_scope)
open Crypto.ARM64.Imported (read8_of_cell)
open Discv5.Imported
open Secp256k1LiftX (liftX ProjectivePoint)
open Secp256k1Decompress (coordinateAt coordinateBytes)
open Secp256k1Decompress.RISCV64
open Secp256k1PointAffine.RISCV64
  (view_scoped view_octets view_rights replay_transport replay_frame write_event only_fetch)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

structure Input (s : CPU) (d : Fn) : Prop where
  key : Encoded s.mem (s.reg 10) d
  entry : CallableEntry s

structure Together (s t : CPU) : Prop where
  pc : s.pc = t.pc
  sp : s.reg 2 = t.reg 2
  source : s.reg 10 = t.reg 10
  destination : s.reg 11 = t.reg 11
  link : s.reg 1 = t.reg 1

structure Post (s out : CPU) (d : Fn) : Prop where
  pc : out.pc = s.reg 1
  sp : out.reg 2 = s.reg 2
  registers : ∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = s.reg r
  ok : out.reg 10 = 0#64
  bytes : outputAt s out = rawPoint d

structure Return (s out : CPU) (d : Fn) (events : List (List Access)) : Prop extends Post s out d where
  run : Replay (images s.pc) s events out
  bound : events.length ≤ stepBound
  access : ∀ e ∈ events, ∀ a ∈ e, CallAccess (scope s) (memoryEvent a)
  frame : ∀ p, ¬ (stack s).Contains p → ¬ (destination s).Contains p → out.mem.cells p = s.mem.cells p

variable {s t : CPU} {d e : Fn} {a b : Config} {q : ProjectivePoint} {events : List (List Access)}

theorem Input.transfer (h : Input s d)
    (path : Replay (images (borrowedView s).pc) (borrowedView s) events t)
    (done : Accepted (borrowedView s) t q) (cost : events.length ≤ stepBound)
    (expected : coordinateBytes q.x ++ coordinateBytes q.y = rawPoint d) :
    ∃ out, Return s out d events := by
  have loan := path.borrowed_accesses (view_scoped (scope s) s)
  obtain ⟨out, actual, agrees⟩ := replay_transport path (view_octets (scope s) s) (view_rights (scope s) s)
  have reg (r : Reg) : out.reg r = t.reg r :=
    congrArg (fun gprs => (CPU.mk 0 gprs out.mem).reg r) agrees.registers.symm
  have data (p : Addr) : coordinateAt out.mem p = coordinateAt t.mem p := by
    unfold coordinateAt
    congr 1
    funext i
    exact congrArg UInt8.ofBitVec (agrees.memory _).symm
  refine ⟨out,⟨agrees.pc.symm.trans done.pc, (reg _).trans done.sp,
    fun i => (reg _).trans (done.registers i), platform_registers actual h.entry.geometry.loaded,
    (reg _).trans done.status, ?_⟩,actual,cost,loan,?_⟩
  · rw [outputAt,data,data]
    exact done.result.trans expected
  · intro p away dst
    apply replay_frame actual p
    intro group inTrace op inGroup writing
    exact ((loan group inTrace op inGroup).2.1 p (write_event writing)).elim away dst

theorem Input.run (h : Input s d) (valid : liftX (tag d) (xCoord d) = some q)
    (expected : coordinateBytes q.x ++ coordinateBytes q.y = rawPoint d) :
    ∃ tr out, Return s out d tr ∧ AcceptedTrace (borrowedView s) q tr := by
  have mode : liftX (inputTag s) (inputX s) = some q := by
    rw [show inputTag s = tag d from h.key.values.1, show inputX s = xCoord d from h.key.values.2.2]
    exact valid
  have v := h.entry.in_view
  obtain ⟨t,tr,path,done,cost,trace⟩ :=
    v.geometry.accept v.constants v.inverseExponent v.lift_fetch v.affine_fetch mode
  obtain ⟨out,ret⟩ := h.transfer path done cost expected
  exact ⟨tr,out,ret,trace⟩

theorem pair (h : Input s d) (k : Input t e) (pub : Public a b)
    (l : a.scalar = some d) (r : b.scalar = some e) (cpu : Together s t) :
    ∃ tr u v, Return s u d tr ∧ Return t v e tr := by
  obtain ⟨tagEq,xEq,rawEq⟩ := pub.same_point l r
  have same : SamePublic s t := ⟨cpu.pc,cpu.sp,cpu.source,cpu.destination,cpu.link,
    h.key.values.1.trans (tagEq.trans k.key.values.1.symm),
    h.key.values.2.2.trans (xEq.trans k.key.values.2.2.symm)⟩
  obtain ⟨point,valid,bytes⟩ := lifted l
  obtain ⟨tr,u,f,left⟩ := h.run valid bytes
  rw [tagEq,xEq] at valid
  obtain ⟨other,v,g,right⟩ := k.run valid (bytes.trans rawEq)
  have trace := same.in_view.accept_trace h.entry.in_view k.entry.in_view left right
  exact ⟨tr,u,v,f,trace.symm ▸ g⟩

end Discv5.Init.RISCV64.Expand
