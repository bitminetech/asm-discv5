import ImportedProofs.Secp256k1ECDH.RISCV64.MulReturn

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.HMACSHA256 (regionSlice)
open Secp256k1PointMul (Accumulates)
open Secp256k1PointMul.RISCV64 (pointAt Reduced)
open Secp256k1LiftX (ProjectivePoint)
open Discv5.DeriveKeys (encodedPeer)

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
attribute [local irreducible] liftState

def productSlot (s : CPU) := regionSlice (stack s) 1120 96

structure Product (s u t : CPU) (p : ProjectivePoint) : Prop where
  pc : t.pc = s.pc + 0x1cc#64
  sp : t.reg 2 = s.reg 2 - 400#64
  dest : t.reg 18 = s.reg 12
  frame : StackFrame s t
  saved : ∀ q, (saveArea s).Contains q → t.mem.cells q = u.mem.cells q
  reduced : Reduced t.mem (productSlot s).base
  computed : Accumulates (encodedPeer p) (scalarWords s).value (pointAt t.mem (productSlot s).base)

theorem mul_result {s u m t : CPU} {events} {p : ProjectivePoint}
    (h : Entry s) (trace : ValidationTrace s u events) (state : Validated s u)
    (call : MulCall s.pc u m) (lift : peerPoint s = some p)
    (ret : MulReturned m t) : Product s u t p := by
  have slots := mul_stack h state call
  have data := mul_values h state call lift
  have frame := mul_frame h trace state call
  have result := ret.computed
  rw [data.point, data.scalar, slots.output] at result
  have reduced := ret.reduced
  rw [slots.output] at reduced
  refine ⟨ret.pc.trans slots.continuation, ?_, ret.dest.trans (call.dest.trans state.dest),
    ?_, ?_, reduced, result⟩
  · rw [ret.sp, call.stack, state.sp]
  · intro q outside
    exact (ret.frame q (fun hit => outside (h.substack slots.scratch (by decide) q hit))
      (fun hit => outside (h.substack slots.output (by decide) q hit))).trans (frame q outside)
  · intro q saved
    have area : saveArea s = regionSlice (stack s) 1280 104 := rfl
    have spare := h.separate slots.scratch area (by decide) (by decide)
    have other := h.separate slots.output area (by decide) (by decide)
    have scalar := h.separate slots.key area (by decide) (by decide)
    rw [ret.frame q (fun hit => spare q ⟨hit, saved⟩) (fun hit => other q ⟨hit, saved⟩)]
    apply prepare_outside h state call q
    · rw [← slots.key]
      exact fun hit => scalar q ⟨hit, saved⟩

end Discv5.Imported.Secp256k1ECDH.RISCV64
