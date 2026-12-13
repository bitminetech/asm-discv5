import ImportedProofs.Secp256k1Verify.RISCV64.PointLocals
import ImportedProofs.Secp256k1Verify.RISCV64.PointAddReplay

namespace Discv5.Imported.Secp256k1Verify.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.HMACSHA256 (regionSlice_inside regionSlice_subset)
open Crypto.HMACSHA256.RISCV64 (frameSlots frameSlot)
open Secp256k1PointAdd (Adds affine)
open Secp256k1PointMul.RISCV64 (pointAt Reduced)

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

structure LocalPointSum (s u t : CPU) : Prop where
  pc : t.pc = s.pc + 0x64a#64
  state : ScalarState s t
  output : LocalPoint s t 384
  value : Adds (pointAt u.mem (pointSlot s 192 96).base) (pointAt u.mem (pointSlot s 288 96).base)
    (pointAt t.mem (pointSlot s 384 96).base)
  frame : ∀ p, ¬ (pointWork s).Contains p → ¬ (pointSlot s 384 96).Contains p → t.mem.cells p = u.mem.cells p

private theorem sum_operands {s u : CPU} (pc : u.pc = s.pc + BitVec.ofNat 64 Site.sum.argumentOffset) :
    CallOperands .sum s.pc u (Site.sum.calledState u) := Site.operands .sum s.pc u pc

attribute [local irreducible] Site.calledState

def PointAddTrace (s u : CPU) (events : List (List Access)) : Prop :=
  PointCallAt s u .sum ∧
    ∃ inv : Secp256k1PointAdd.RISCV64.Invocation (sumBase s),
      inv.cpu = sumView s (Site.sum.calledState u) ∧
      events = observations Site.sum.path u ++ Secp256k1PointAdd.RISCV64.trace inv.cpu

theorem CallableEntry.point_add_local {s u : CPU} {pre : List (List Access)} (c : CallableEntry s)
    (curve : CurveConstants s) (past : Replay (images s.pc) s pre u)
    (pc : u.pc = s.pc + BitVec.ofNat 64 Site.sum.argumentOffset) (state : ScalarState s u)
    (first : LocalPoint s u 192) (second : LocalPoint s u 288) :
    ∃ t events, Replay (images s.pc) u events t ∧ LocalPointSum s u t ∧
      events.length = 4 + Secp256k1PointAdd.RISCV64.stepBound ∧ PointAddTrace s u events := by
  let h := c.geometry
  have args := sum_operands pc
  have geo := point_add_regions state.stack args
  have fields := h.field_placed curve state
  have modAddr : (Secp256k1PointAdd.RISCV64.modulus (sumBase s)).base = s.pc + 0x17b8#64 := by
    unfold Secp256k1PointAdd.RISCV64.modulus sumBase
    change s.pc + 0xb80#64 + _ = _
    rw [BitVec.add_assoc]
    rfl
  have b3Addr : (Secp256k1PointAdd.RISCV64.b3 (sumBase s)).base = s.pc + 0x18c8#64 := by
    unfold Secp256k1PointAdd.RISCV64.b3 sumBase
    change s.pc + 0xb80#64 + _ = _
    rw [BitVec.add_assoc]
    rfl
  have localPoints (i : Secp256k1PointAdd.RISCV64.Input) : LocalPoint s u (192 + i.offset) := by
    cases i <;> assumption
  have values : PointAddValues (sumBase s) (Site.sum.calledState u) := by
    constructor
    · rw [args.memory,modAddr]
      exact fields.modulus
    · rw [args.memory,modAddr,BitVec.add_assoc]
      exact congrArg BitVec.toNat fields.inverse
    · rw [args.memory,b3Addr]
      exact fields.tripleB
    · intro i; rw [args.memory,geo.source]; exact (localPoints i).reduced.x
    · intro i; rw [args.memory,geo.source]; exact (localPoints i).reduced.y
    · intro i; rw [args.memory,geo.source]; exact (localPoints i).reduced.z
    · intro i; rw [args.memory,geo.source]; exact (localPoints i).valid
  obtain ⟨t,events,run,child,count,traced⟩ := c.point_add_child past pc state.stack values
  have tf : 1376+96 ≤ (stack s).bytes := by change _ ≤ 1936; decide
  have wf : 0+992 ≤ (stack s).bytes := by change _ ≤ 1936; decide
  have inside := regionSlice_subset (stack s) 400 592 0 992 h.stackRead.extent (by decide) (by decide) wf
  have kept (p : Addr) (work : ¬ (pointWork s).Contains p) (dest : ¬ (pointSlot s 384 96).Contains p) :
      t.mem.cells p = u.mem.cells p :=
    child.frame p (by rw [geo.stack]; exact fun hit => work (inside p hit)) (by rwa [geo.result])
  have stable (p : Addr) (hit : (linked s).Contains p) : t.mem.cells p = s.mem.cells p :=
    (kept p (fun w => h.stackImage p ⟨regionSlice_inside _ _ _ h.stackRead.extent wf p w,hit⟩)
      (fun w => h.stackImage p ⟨regionSlice_inside _ _ _ h.stackRead.extent tf p w,hit⟩)).trans (state.stable p hit)
  have out := (child.saved (frameSlot 5) (by decide)).trans args.output
  have ord := (child.saved (frameSlot 10) (by decide)).trans args.orderPtr
  have result := child.result
  rw [geo.source .first,geo.source .second,geo.result,args.memory] at result
  have reduced := child.reduced
  rw [geo.result] at reduced
  exact ⟨t,events,run,⟨child.pc,⟨child.sp.trans state.stack,out.trans state.output,ord.trans state.orderPtr,stable⟩,
    ⟨reduced,result.1⟩,result,kept⟩,count,⟨⟨pc,state.stack,state.orderPtr⟩,traced⟩⟩

end Discv5.Imported.Secp256k1Verify.RISCV64
