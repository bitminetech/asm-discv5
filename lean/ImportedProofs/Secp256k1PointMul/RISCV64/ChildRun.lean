import ImportedProofs.Secp256k1PointMul.RISCV64.ChildGeometry
import ImportedProofs.Secp256k1PointAdd.RISCV64.Functional
import ImportedProofs.Secp256k1PointDouble.RISCV64.Functional

namespace Discv5.Imported.Secp256k1PointMul.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots allPerm_eq_of_perm)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Secp256k1PointDouble (Doubles)
open Secp256k1PointAdd (Adds)
open MemoryView (view view_mem)

set_option maxRecDepth 16000

structure ChildReturn {base : Addr} (inv : Invocation base) (s t : CPU)
    (continuation : Addr) (bytes : Nat) (written : Local) : Prop where
  pc : t.pc = continuation
  stack : t.reg 2 = coreSP inv.cpu
  saved : ∀ slot ∈ frameSlots, t.reg slot.register = s.reg slot.register
  platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → t.reg r = s.reg r
  frame : ∀ p, ¬(nested inv.cpu bytes).Contains p → ¬(localRegion inv.cpu written).Contains p →
    t.mem.cells p = s.mem.cells p

theorem ChildReturn.outside {base : Addr} {inv : Invocation base} {s t : CPU}
    {pc : Addr} {bytes : Nat} {slot : Local} (run : ChildReturn inv s t pc bytes slot)
    (fits : bytes ≤ 592) (p : Addr) (away : ¬(RISCV64.stack inv.cpu).Contains p) :
    t.mem.cells p = s.mem.cells p :=
  run.frame p (fun h => away (nested_inside (stack_valid inv) fits p h))
    (fun h => away (local_inside (stack_valid inv) slot p h))

theorem LiveMemory.keep {base : Addr} {inv : Invocation base} {s t : CPU} {events}
    (start : LiveMemory inv s) (run : Replay (familyAt base) s events t)
    (outer : ∀ p, ¬(RISCV64.stack inv.cpu).Contains p → t.mem.cells p = s.mem.cells p) : LiveMemory inv t := by
  have modBytes (p : Addr) (h : (modulus base).Contains p) : t.mem.cells p = s.mem.cells p :=
    outer p (fun hp => inv.stackModulus p ⟨hp,h⟩)
  have b3Bytes (p : Addr) (h : (b3 base).Contains p) : t.mem.cells p = s.mem.cells p :=
    outer p (fun hp => inv.stackB3 p ⟨hp,h⟩)
  have field := readonly_field inv.modulusValid 0 (by change 32 ≤ 72; decide) modBytes
  have b3Field := readonly_field inv.b3Valid 0 (by change 32 ≤ 32; decide) b3Bytes
  simp only [BitVec.add_zero] at field b3Field
  have invWord : t.mem.read64 ((modulus base).base + 32#64) = s.mem.read64 ((modulus base).base + 32#64) := by
    apply Secp256k1PointAffine.RISCV64.read64_agree
    intro n hn
    apply modBytes
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ inv.modulusValid _ (by change 32 + n < 72; omega)
  refine ⟨run.keeps_code start.loaded, ?_, fun p h => Replay.read_byte run (start.stackRead p h),
    fun p h => Replay.write_byte run (start.stackWrite p h), fun p h => Replay.read_byte run (start.modulusRead p h),
    ⟨start.b3Read.extent, start.b3Read.aligned, fun p h => Replay.read_byte run (start.b3Read.bytes p h)⟩,
    field.trans start.fieldValue, (congrArg BitVec.toNat invWord).trans start.inverseValue,
    b3Field.trans start.b3Value⟩
  intro i
  exact (allPerm_eq_of_perm run.keeps_permissions (·.x) _ _).trans (start.executable i)

theorem double_body {base : Addr} {inv : Invocation base} {s : CPU} (r : DoubleReady inv s) :
    ∃ t, let child := doubleInvocation r
      Replay (familyAt base) s (Secp256k1PointDouble.RISCV64.trace child.cpu) t ∧
      (Secp256k1PointDouble.RISCV64.trace child.cpu).length = Secp256k1PointDouble.RISCV64.stepBound ∧
      ChildReturn inv s t (base + 0xa4#64) 432 .accumulator ∧
      Reduced t.mem (localRegion inv.cpu .accumulator).base ∧
      Doubles (pointAt s.mem (localRegion inv.cpu .accumulator).base)
        (pointAt t.mem (localRegion inv.cpu .accumulator).base) := by
  let scope := Secp256k1PointDouble.RISCV64.scopeAt (doubleBase base) s
  let child := doubleInvocation r
  have body := Secp256k1PointDouble.RISCV64.serial child
  obtain ⟨t, replay, same, frame⟩ := restore_replay (scope := scope) body.replay s rfl
  have ret := body.pc
  have sp := body.sp
  have saved := body.savedRegs
  have platform := body.platform
  rw [same] at ret sp saved platform
  change t.pc = s.reg 1 at ret
  change t.reg 2 = s.reg 2 at sp
  have returned : ChildReturn inv s t (base + 0xa4#64) 432 .accumulator := by
    refine ⟨ret.trans r.link, sp.trans r.stack, saved, platform, ?_⟩
    intro p hn hd
    apply frame
    rintro (inside | inside)
    · exact hn (double_stack r ▸ inside)
    · exact hd (double_output r ▸ inside)
  have output := body.output
  rw [same] at output
  have ox := output.x
  have oy := output.y
  have oz := output.z
  change ValueAt (MemoryView.restrictMem scope t.mem) (Secp256k1PointDouble.RISCV64.destination s).base < _ at ox
  change ValueAt (MemoryView.restrictMem scope t.mem) ((Secp256k1PointDouble.RISCV64.destination s).base + 32#64) < _ at oy
  change ValueAt (MemoryView.restrictMem scope t.mem) ((Secp256k1PointDouble.RISCV64.destination s).base + 64#64) < _ at oz
  rw [double_output r, value_restrict] at ox oy oz
  have law := output.doubles
  have lifted := congrArg (fun m => pointAt m (Secp256k1PointDouble.RISCV64.destination s).base)
    (show (view scope t).mem = MemoryView.restrictMem scope t.mem from rfl)
  have result := lifted.trans (point_restrict scope t.mem _)
  rw [show Secp256k1PointDouble.RISCV64.pointAt (view scope t).mem (Secp256k1PointDouble.RISCV64.destination child.cpu).base =
      pointAt t.mem (Secp256k1PointDouble.RISCV64.destination s).base from result] at law
  change Doubles (pointAt (MemoryView.restrictMem scope s.mem) (Secp256k1PointDouble.RISCV64.source s).base)
    (pointAt t.mem (Secp256k1PointDouble.RISCV64.destination s).base) at law
  rw [double_source r, double_output r, point_restrict] at law
  exact ⟨t, embed_double replay, body.steps, returned, ⟨ox,oy,oz⟩, law⟩

theorem add_body {base : Addr} {inv : Invocation base} {s : CPU} (r : AddReady inv s) :
    ∃ t, let child := addInvocation r
      Replay (familyAt base) s (Secp256k1PointAdd.RISCV64.trace child.cpu) t ∧
      (Secp256k1PointAdd.RISCV64.trace child.cpu).length = Secp256k1PointAdd.RISCV64.stepBound ∧
      ChildReturn inv s t (base + 0xae#64) 592 .candidate ∧
      Reduced t.mem (localRegion inv.cpu .candidate).base ∧
      Adds (pointAt s.mem (localRegion inv.cpu .accumulator).base)
        (pointAt s.mem (localRegion inv.cpu .base).base) (pointAt t.mem (localRegion inv.cpu .candidate).base) := by
  let scope := Secp256k1PointAdd.RISCV64.scopeAt (addBase base) s
  let child := addInvocation r
  have body := Secp256k1PointAdd.RISCV64.serial child
  obtain ⟨t, replay, same, frame⟩ := restore_replay (scope := scope) body.replay s rfl
  have ret := body.pc
  have sp := body.sp
  have saved := body.savedRegs
  have platform := body.platform
  rw [same] at ret sp saved platform
  change t.pc = s.reg 1 at ret
  change t.reg 2 = s.reg 2 at sp
  have returned : ChildReturn inv s t (base + 0xae#64) 592 .candidate := by
    refine ⟨ret.trans r.link, sp.trans r.stack, saved, platform, ?_⟩
    intro p hn hd
    apply frame
    rintro (inside | inside)
    · exact hn (add_stack r ▸ inside)
    · exact hd (add_output r ▸ inside)
  have output := body.output
  rw [same] at output
  have ox := output.x
  have oy := output.y
  have oz := output.z
  change ValueAt (MemoryView.restrictMem scope t.mem) (Secp256k1PointAdd.RISCV64.destination s).base < _ at ox
  change ValueAt (MemoryView.restrictMem scope t.mem) ((Secp256k1PointAdd.RISCV64.destination s).base + 32#64) < _ at oy
  change ValueAt (MemoryView.restrictMem scope t.mem) ((Secp256k1PointAdd.RISCV64.destination s).base + 64#64) < _ at oz
  rw [add_output r, value_restrict] at ox oy oz
  have law := output.adds
  have lifted := congrArg (fun m => pointAt m (Secp256k1PointAdd.RISCV64.destination s).base)
    (show (view scope t).mem = MemoryView.restrictMem scope t.mem from rfl)
  have result := lifted.trans (point_restrict scope t.mem _)
  rw [show Secp256k1PointAdd.RISCV64.pointAt (view scope t).mem (Secp256k1PointAdd.RISCV64.destination child.cpu).base =
      pointAt t.mem (Secp256k1PointAdd.RISCV64.destination s).base from result] at law
  change Adds (pointAt (MemoryView.restrictMem scope s.mem) (Secp256k1PointAdd.RISCV64.source s .first).base)
    (pointAt (MemoryView.restrictMem scope s.mem) (Secp256k1PointAdd.RISCV64.source s .second).base)
    (pointAt t.mem (Secp256k1PointAdd.RISCV64.destination s).base) at law
  rw [add_source r .first, add_source r .second, add_output r, point_restrict, point_restrict] at law
  exact ⟨t, embed_add replay, body.steps, returned, ⟨ox,oy,oz⟩, law⟩

end Discv5.Imported.Secp256k1PointMul.RISCV64
