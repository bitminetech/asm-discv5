import ImportedProofs.Secp256k1ECDH.ARM64.MulReturn

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (Word)
open Crypto.HMACSHA256 (regionSlice)
open Secp256k1PointMul (Accumulates)
open Secp256k1PointMul.ARM64 (pointAt Reduced)
open Secp256k1LiftX (ProjectivePoint)
open Discv5.DeriveKeys (encodedPeer)

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
attribute [local irreducible] liftState

def productSlot (s : State) := regionSlice (stack s) 1056 96

structure Product (s u t : State) (p : ProjectivePoint) : Prop where
  pc : t.pc = s.pc + 0xa4#64
  sp : t.sp = s.sp - 384#64
  dest : t.readReg64 .x20 = s.readReg64 .x2
  live : t.status = .Running
  frame : StackFrame s t
  saved : ∀ q, (spilled s).Contains q → t.mem.cells q = u.mem.cells q
  reduced : Reduced t.mem (productSlot s).base
  computed : Accumulates (encodedPeer p) (scalarWords s).value (pointAt t.mem (productSlot s).base)

theorem mul_result {s u m t : State} {events} {p : ProjectivePoint}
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
    ret.live, ?_, ?_, reduced, result⟩
  · rw [ret.sp, call.stack, state.sp]
  · intro q outside
    exact (ret.frame q (fun hit => outside (h.substack slots.scratch (by decide) q hit))
      (fun hit => outside (h.substack slots.output (by decide) q hit))).trans (frame q outside)
  · intro q saved
    have area : spilled s = regionSlice (stack s) 1216 96 := spilled_slice s
    have spare := h.separate slots.scratch area (by decide) (by decide)
    have other := h.separate slots.output area (by decide) (by decide)
    have scalar := h.separate slots.key area (by decide) (by decide)
    rw [ret.frame q (fun hit => spare q ⟨hit, saved⟩) (fun hit => other q ⟨hit, saved⟩)]
    apply prepare_outside h state call q
    · rw [← slots.key]
      exact fun hit => scalar q ⟨hit, saved⟩

end Discv5.Imported.Secp256k1ECDH.ARM64
