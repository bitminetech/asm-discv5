import ImportedProofs.Secp256k1Verify.RISCV64.PointMulReplay
import ImportedProofs.Secp256k1Verify.RISCV64.ScalarLocal

namespace Discv5.Imported.Secp256k1Verify.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.ModPow.RISCV64 (read_limbs_of_agreement read_word_of_agreement)
open Secp256k1PointDouble (prime Valid)
open Secp256k1PointAdd (affine)
open Secp256k1PointMul.RISCV64 (pointAt ValueAt Reduced)

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

structure FieldPlaced (base : Addr) (u : CPU) : Prop where
  modulus : (readLimbs u.mem (base + 0x17b8#64)).value = prime
  inverse : u.mem.read64 (base + 0x17d8#64) = 0xd838091dd2253531#64
  one : (readLimbs u.mem (base + 0x17e0#64)).value = 0x1000003d1
  tripleB : (readLimbs u.mem (base + 0x18c8#64)).value = 0x1500005025
  exponent : (readLimbs u.mem (base + 0x1908#64)).value = Secp256k1PointAffine.inverseExponent

theorem Entry.field_placed {s u : CPU} (h : Entry s) (curve : CurveConstants s) (state : ScalarState s u) :
    FieldPlaced s.pc u := by
  have value (off : Nat) (fits : off+32 ≤ (linked s).bytes) :=
    read_limbs_of_agreement s.mem u.mem (regionSlice (linked s) off 32)
      (regionSlice_valid _ _ _ h.imageRead.extent fits)
      (by change 32 ≤ 32; decide)
      (fun p hit => state.stable p (regionSlice_inside _ _ _ h.imageRead.extent fits p hit))
  have inverse := read_word_of_agreement s.mem u.mem (linked s) h.imageRead.extent state.stable 0x17d8
    (by change _ ≤ 0x1988; decide)
  exact ⟨(congrArg Crypto.P256.ModAdd.Words.value (value 0x17b8 (by change _ ≤ 0x1988; decide))).trans curve.fieldModulus,
    inverse.trans curve.fieldInverse,
    (congrArg Crypto.P256.ModAdd.Words.value (value 0x17e0 (by change _ ≤ 0x1988; decide))).trans
      (curve.fieldOne.trans Secp256k1LiftX.montgomery_one),
    (congrArg Crypto.P256.ModAdd.Words.value (value 0x18c8 (by change _ ≤ 0x1988; decide))).trans curve.b3,
    (congrArg Crypto.P256.ModAdd.Words.value (value 0x1908 (by change _ ≤ 0x1988; decide))).trans curve.affineExponent⟩

structure LocalPoint (s t : CPU) (off : Nat) : Prop where
  reduced : Reduced t.mem (pointSlot s off 96).base
  valid : Valid (pointAt t.mem (pointSlot s off 96).base)

def pointWork (s : CPU) := regionSlice (stack s) 0 992

structure LocalProduct (s u t : CPU) (site : Site) : Prop where
  pc : t.pc = s.pc + BitVec.ofNat 64 (site.offset+4)
  state : ScalarState s t
  output : LocalPoint s t site.destination
  value : affine (pointAt t.mem (pointSlot s site.destination 96).base) =
    Secp256k1PointMul.scalarMul (affine (pointAt u.mem (pointSlot s site.other 96).base)) (localWord s u site.operand)
  frame : ∀ p, ¬ (pointWork s).Contains p → ¬ (pointSlot s site.destination 96).Contains p →
    t.mem.cells p = u.mem.cells p

private theorem actual_operands (site : Site) (base : Addr) (u : CPU)
    (pc : u.pc = base + BitVec.ofNat 64 site.argumentOffset) :
    CallOperands site base u (site.calledState u) := site.operands base u pc

attribute [local irreducible] Site.calledState

structure PointCallAt (s u : CPU) (site : Site) : Prop where
  pc : u.pc = s.pc + BitVec.ofNat 64 site.argumentOffset
  sp : u.reg 2 = s.reg 2 - 944#64
  orderPtr : u.reg 25 = s.pc + 0x1820#64

def PointMulTrace (s u : CPU) (site : Site) (events : List (List Access)) : Prop :=
  PointCallAt s u site ∧
    ∃ (inv : Secp256k1PointMul.RISCV64.Invocation (scalarBase s)) (inside : List (List Access)),
      inv.cpu = scalarView s (site.calledState u) ∧ Secp256k1PointMul.RISCV64.CallableTrace inv inside ∧
        events = observations site.path u ++ inside

theorem CallableEntry.point_mul_local {s u : CPU} {pre : List (List Access)} (c : CallableEntry s)
    (curve : CurveConstants s) (site : Site) (kind : site.child = .scalar)
    (past : Replay (images s.pc) s pre u) (pc : u.pc = s.pc + BitVec.ofNat 64 site.argumentOffset)
    (state : ScalarState s u) (point : LocalPoint s u site.other) :
    ∃ t events, Replay (images s.pc) u events t ∧ LocalProduct s u t site ∧
      events.length = 4 + Secp256k1PointMul.RISCV64.instructionCount ∧ PointMulTrace s u site events := by
  let h := c.geometry
  have args : CallOperands site s.pc u (site.calledState u) := actual_operands site s.pc u pc
  have geo := site.point_mul_regions kind state.stack args
  have fields := h.field_placed curve state
  have modAddr : (Secp256k1PointMul.RISCV64.modulus (scalarBase s)).base = s.pc + 0x17b8#64 := by
    unfold Secp256k1PointMul.RISCV64.modulus scalarBase
    change s.pc + 0xa20#64 + _ = _
    rw [BitVec.add_assoc]
    rfl
  have tripleAddr : (Secp256k1PointMul.RISCV64.b3 (scalarBase s)).base = s.pc + 0x18c8#64 := by
    unfold Secp256k1PointMul.RISCV64.b3 Secp256k1PointAdd.RISCV64.b3 Secp256k1PointMul.RISCV64.addBase scalarBase
    change s.pc + 0xa20#64 + _ + _ = _
    rw [BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have values : ScalarPointValues (scalarBase s) (site.calledState u) := by
    constructor
    · rw [args.memory, modAddr]
      exact fields.modulus
    · rw [args.memory, modAddr, BitVec.add_assoc]
      exact congrArg BitVec.toNat fields.inverse
    · rw [args.memory, modAddr, BitVec.add_assoc]
      exact fields.one
    · rw [args.memory, tripleAddr]
      exact fields.tripleB
    · simpa only [args.memory, geo.point] using point.reduced
    · simpa only [args.memory, geo.point] using point.valid
  obtain ⟨t, events, run, child, count, traced⟩ := c.point_mul_child site kind past pc state.stack values
  have kept (p : Addr) (work : ¬ (pointWork s).Contains p)
      (output : ¬ (pointSlot s site.destination 96).Contains p) : t.mem.cells p = u.mem.cells p :=
    child.frame p (by rwa [geo.stack]) (by rwa [geo.result])
  have df : 992 + site.destination + 96 ≤ (stack s).bytes := by change _ ≤ 1936; cases site <;> decide
  have wf : 0 + 992 ≤ (stack s).bytes := by change _ ≤ 1936; decide
  have image (p : Addr) (hit : (linked s).Contains p) : t.mem.cells p = s.mem.cells p :=
    (kept p (fun w => h.stackImage p ⟨regionSlice_inside _ _ _ h.stackRead.extent wf p w,hit⟩)
      (fun w => h.stackImage p ⟨regionSlice_inside _ _ _ h.stackRead.extent df p w,hit⟩)).trans (state.stable p hit)
  have out := (child.saved (Crypto.HMACSHA256.RISCV64.frameSlot 5) (by decide)).trans args.output
  have ord := (child.saved (Crypto.HMACSHA256.RISCV64.frameSlot 10) (by decide)).trans args.orderPtr
  have value := child.result
  unfold Secp256k1PointMul.RISCV64.scalarAt at value
  rw [geo.point, geo.scalar, geo.result, args.memory] at value
  exact ⟨t,events,run,⟨child.pc,⟨child.sp.trans state.stack,out.trans state.output,ord.trans state.orderPtr,image⟩,
    ⟨geo.result ▸ child.reduced,value.1⟩,value.2,kept⟩,count,⟨⟨pc,state.stack,state.orderPtr⟩,traced⟩⟩

end Discv5.Imported.Secp256k1Verify.RISCV64
