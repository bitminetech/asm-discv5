import ImportedProofs.Secp256k1Verify.RISCV64.PointLocals
import ImportedProofs.Secp256k1Verify.RISCV64.AffineReplay
import ImportedProofs.Secp256k1Verify.Point

namespace Discv5.Imported.Secp256k1Verify.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_subset)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Secp256k1PointAdd (affine)
open Secp256k1PointDouble (montgomeryPoint)
open Secp256k1PointMul.RISCV64 (pointAt ValueAt)
open Secp256k1PointAffine.RISCV64 (fieldRecord exponentRecord callInput callOutput xValue yValue zValue
  xAddress inputWord productOutput ProductSite.coordinate)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

structure LocalAffine (s u t : CPU) : Prop where
  pc : t.pc = s.pc + 0x652#64
  state : ScalarState s t
  check : ∀ r, 0 < r → decide (localWord s t 480 % order = r) =
    checkPoint r (affine (pointAt u.mem (pointSlot s 384 96).base))
  frame : ∀ p, ¬ (pointWork s).Contains p → ¬ (pointSlot s 480 64).Contains p → t.mem.cells p = u.mem.cells p

private theorem affine_operands {s u : CPU} (pc : u.pc = s.pc + BitVec.ofNat 64 Site.normalize.argumentOffset) :
    CallOperands .normalize s.pc u (Site.normalize.calledState u) := Site.operands .normalize s.pc u pc

attribute [local irreducible] Site.calledState

def AffineTrace (s u : CPU) (events : List (List Access)) : Prop :=
  PointCallAt s u .normalize ∧ AffineInnerTrace u events

theorem CallableEntry.affine_local {s u : CPU} {pre : List (List Access)} (c : CallableEntry s)
    (curve : CurveConstants s) (past : Replay (images s.pc) s pre u)
    (pc : u.pc = s.pc + BitVec.ofNat 64 Site.normalize.argumentOffset)
    (state : ScalarState s u) (point : LocalPoint s u 384) :
    ∃ t events, Replay (images s.pc) u events t ∧ LocalAffine s u t ∧
      events.length ≤ 3 + Secp256k1PointAffine.RISCV64.stepBound ∧ AffineTrace s u events := by
  let h := c.geometry
  let v := Site.normalize.calledState u
  have args := affine_operands pc
  have geo := point_affine_regions state.stack args
  have fields := h.field_placed curve state
  have modAddr : (fieldRecord v).base = s.pc + 0x17b8#64 := by
    unfold fieldRecord
    rw [geo.image]
    change s.pc + 0x1010#64 + _ = _
    rw [BitVec.add_assoc]
    rfl
  have expAddr : (exponentRecord v).base = s.pc + 0x1908#64 := by
    unfold exponentRecord
    rw [geo.image]
    change s.pc + 0x1010#64 + _ = _
    rw [BitVec.add_assoc]
    rfl
  have values : AffineValues v := by
    constructor
    · rw [args.memory,modAddr]
      exact fields.modulus
    · rw [args.memory,modAddr,BitVec.add_assoc]
      exact congrArg BitVec.toNat fields.inverse
    · rw [args.memory,modAddr,BitVec.add_assoc]
      exact fields.one
    · rw [args.memory,expAddr]
      exact fields.exponent
    · rw [args.memory,geo.source]; exact point.reduced.x
    · rw [args.memory,geo.source]; exact point.reduced.y
    · rw [args.memory,geo.source]; exact point.reduced.z
  obtain ⟨t,events,run,child,next,sp,count,traced⟩ := c.affine_child past pc state.stack values
  have tf : 1472+64 ≤ (stack s).bytes := by change _ ≤ 1936; decide
  have wf : 0+992 ≤ (stack s).bytes := by change _ ≤ 1936; decide
  have inside := regionSlice_subset (stack s) 608 384 0 992 h.stackRead.extent (by decide) (by decide) wf
  have kept (p : Addr) (work : ¬ (pointWork s).Contains p) (dest : ¬ (pointSlot s 480 64).Contains p) :
      t.mem.cells p = u.mem.cells p :=
    (child.frame p (by rw [geo.stack]; exact fun hit => work (inside p hit)) (by rwa [geo.result])).trans
      (congrArg (fun m : Crypto.RISCV64.Memory => m.cells p) args.memory)
  have stable (p : Addr) (hit : (linked s).Contains p) : t.mem.cells p = s.mem.cells p :=
    (kept p (fun w => h.stackImage p ⟨regionSlice_inside _ _ _ h.stackRead.extent wf p w,hit⟩)
      (fun w => h.stackImage p ⟨regionSlice_inside _ _ _ h.stackRead.extent tf p w,hit⟩)).trans (state.stable p hit)
  have out := (child.saved 5).trans args.output
  have ord := (child.saved 10).trans args.orderPtr
  refine ⟨t,events,run,⟨next,⟨sp.trans state.stack,out.trans state.output,ord.trans state.orderPtr,stable⟩,?_,kept⟩,count,⟨⟨pc,state.stack,state.orderPtr⟩,traced⟩⟩
  intro r positive
  have actual := congrArg Prod.fst child.coordinates
  have xAddr : xAddress v = (pointSlot s 480 32).base := by
    unfold xAddress productOutput
    rw [geo.result]
    simp [regionSlice, point_slot_base, ProductSite.coordinate]
  change (readLimbs t.mem (xAddress v)).value = (Secp256k1PointAffine.affine (xValue v) (yValue v) (zValue v)).1 at actual
  rw [xAddr] at actual
  change localWord s t 480 = _ at actual
  rw [actual, child_check _ _ _ _ positive]
  have formula : montgomeryPoint (xValue v) (yValue v) (zValue v) =
      pointAt u.mem (pointSlot s 384 96).base := by
    unfold xValue yValue zValue pointAt inputWord
    rw [args.memory, geo.source]
    simp [regionSlice, ProductSite.coordinate]
    rfl
  rw [formula]

end Discv5.Imported.Secp256k1Verify.RISCV64
