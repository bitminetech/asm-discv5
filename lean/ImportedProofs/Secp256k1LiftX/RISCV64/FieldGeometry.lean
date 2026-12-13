import ImportedProofs.Secp256k1LiftX.RISCV64.FieldAdmission
import ImportedProofs.Secp256k1LiftX.RISCV64.PowerGeometry

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice stackRegion_slice)
open Crypto.P256.ModMul.RISCV64 (stackRegion resultRegion leftRegion rightRegion constantRegion)
open Crypto.P256.PointLoad.ARM64 (FieldOp)

inductive FieldSite where
  | encode | squareX | cube | radicand | squareY | decode | negate

def FieldSite.call : FieldSite → CallSite
  | .encode => .encode
  | .squareX => .squareX
  | .cube => .cube
  | .radicand => .radicand
  | .squareY => .squareY
  | .decode => .decode
  | .negate => .negate

def FieldSite.op : FieldSite → FieldOp
  | .radicand => .add
  | .negate => .sub
  | _ => .mul

theorem FieldSite.target (k : FieldSite) : k.call.target = fieldRoutine k.op := by
  cases k <;> rfl

inductive FieldSlot where
  | work (offset : Nat)
  | image (offset : Nat)
  | x

def FieldSlot.region (s : CPU) : FieldSlot → Region
  | .work n => regionSlice (stackAt s) n 32
  | .image n => regionSlice (imageAt s) n 32
  | .x => ⟨s.reg 10, 32⟩

def FieldSite.result : FieldSite → FieldSlot
  | .encode => .x
  | .squareX | .cube | .radicand => .work 240
  | .squareY | .decode => .work 304
  | .negate => .work 272

def FieldSite.lhs : FieldSite → FieldSlot
  | .encode => .work 208
  | .squareX => .x
  | .cube | .radicand => .work 240
  | .squareY | .decode => .work 272
  | .negate => .work 368

def FieldSite.rhs : FieldSite → FieldSlot
  | .encode => .image 0x10b0
  | .squareX | .cube => .x
  | .radicand => .image 0x1198
  | .squareY | .negate => .work 272
  | .decode => .work 336

def multiplierScratch (s : CPU) : Region := regionSlice (stackAt s) 176 32
def multiplierConfig (s : CPU) : Region := regionSlice (imageAt s) 0x1068 40

structure FieldGeometry (k : FieldSite) (initial entry : CPU) : Prop where
  scratch : stackRegion entry = multiplierScratch initial
  result : resultRegion entry = k.result.region initial
  lhs : leftRegion entry = k.lhs.region initial
  rhs : rightRegion entry = k.rhs.region initial
  config : constantRegion entry = multiplierConfig initial
  link : (entry.reg 1).toNat % 2 = 0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem FieldSite.geometry (k : FieldSite) {initial before : CPU}
    (pc : before.pc = initial.pc + BitVec.ofNat 64 k.call.startOffset)
    (sp : before.reg 2 = initial.reg 2 - 304#64)
    (out : before.reg 9 = initial.reg 10)
    (pool : before.reg 27 = initial.pc + 0x1068#64) (even : initial.pc.toNat % 2 = 0) :
    FieldGeometry k initial (k.call.entered before) := by
  have e : EnteredChild k.call initial.pc before (k.call.entered before) := k.call.enters pc
  constructor
  · unfold stackRegion multiplierScratch stackAt Crypto.P256.ModMul.RISCV64.savedStack
    rw [e.stack, sp, stackRegion_slice _ _ _ _ (by decide)]
    congr 1
    bv_omega
  · unfold resultRegion
    rw [e.destination]
    cases k <;>
      simp only [FieldSite.call, FieldSite.result, CallSite.pointers, FieldSlot.region,
        sp, out, stackAt, Crypto.HMACSHA256.stackRegion, regionSlice] <;>
      congr 1 <;> bv_omega
  · unfold leftRegion
    rw [e.left]
    cases k <;>
      simp only [FieldSite.call, FieldSite.lhs, CallSite.pointers, FieldSlot.region,
        sp, out, stackAt, Crypto.HMACSHA256.stackRegion, regionSlice] <;>
      congr 1 <;> bv_omega
  · unfold rightRegion
    rw [e.right]
    cases k <;>
      simp only [FieldSite.call, FieldSite.rhs, CallSite.pointers, FieldSlot.region,
        sp, out, pool, pc, imageAt, CallSite.startOffset, stackAt, Crypto.HMACSHA256.stackRegion,
        regionSlice] <;> congr 1 <;> bv_omega
  · unfold constantRegion multiplierConfig
    rw [e.modulus, pool]
    rfl
  · rw [e.link, BitVec.toNat_add]
    cases k <;> simp only [FieldSite.call, CallSite.callOffset, BitVec.toNat_ofNat] <;> omega

end Discv5.Imported.Secp256k1LiftX.RISCV64
