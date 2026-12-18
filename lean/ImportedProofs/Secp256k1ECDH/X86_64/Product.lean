import ImportedProofs.Secp256k1ECDH.X86_64.MulReturn

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256 (regionSlice)
open Secp256k1PointMul (Accumulates)
open Secp256k1PointMul.X86_64 (pointAt Reduced)
open Secp256k1LiftX (ProjectivePoint)
open Discv5.DeriveKeys (encodedPeer)

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
attribute [local irreducible] liftState

def productSlot (s : Cpu) := regionSlice (stack s) 1016 96

structure Product (s u t : Cpu) (p : ProjectivePoint) : Prop where
  pc : t.rip = s.rip + 0xc0#64
  sp : t.regs.get .rsp = s.regs.get .rsp - 344#64
  dest : t.regs.get .r12 = s.regs.get .rdx
  live : t.ms = none
  frame : StackFrame s t
  saved : ∀ q, (saveRegion s).Contains q → t.mem.read q = u.mem.read q
  reduced : Reduced t.mem (productSlot s).base
  computed : Accumulates (encodedPeer p) (scalarWords s).value (pointAt t.mem (productSlot s).base)

theorem mul_result {s u m t : Cpu} {a : Authority} {events} {p : ProjectivePoint}
    (h : Entry s a) (trace : ValidationTrace s a u events) (state : Validated s u)
    (call : MulCall s.rip u m) (lift : peerPoint s = some p)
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
  · rw [ret.sp, call.stack, state.sp, BitVec.sub_add_cancel]
  · intro q outside
    exact (ret.frame q (fun hit => outside (h.substack slots.scratch (by decide) q hit))
      (fun hit => outside (h.substack slots.output (by decide) q hit))).trans (frame q outside)
  · intro q saved
    have area : saveRegion s = regionSlice (stack s) 1216 48 := rfl
    have spare := h.separate slots.scratch area (by decide) (by decide)
    have other := h.separate slots.output area (by decide) (by decide)
    have scalar := h.separate slots.key area (by decide) (by decide)
    have link := h.separate slots.link area (by decide) (by decide)
    rw [ret.frame q (fun hit => spare q ⟨hit, saved⟩) (fun hit => other q ⟨hit, saved⟩)]
    apply prepare_outside h state call q
    · rw [← slots.key]
      exact fun hit => scalar q ⟨hit, saved⟩
    · rw [← slots.link]
      exact fun hit => link q ⟨hit, saved⟩

end Discv5.Imported.Secp256k1ECDH.X86_64
