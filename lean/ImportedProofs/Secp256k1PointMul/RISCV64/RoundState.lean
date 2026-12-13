import ImportedProofs.Secp256k1PointMul.RISCV64.ChildFront

namespace Discv5.Imported.Secp256k1PointMul.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr Reg Memory)
open Crypto.P256.ModPow.RISCV64 (Readable Writable)
open Crypto.HMACSHA256 (regionSlices_disjoint regionSlice_inside regionSlice_valid)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Secp256k1PointDouble (montgomeryPoint)
open Secp256k1PointDouble.RISCV64 (savedMemory)

def roundPC (base : Addr) (remaining : Nat) : Addr :=
  base + (if remaining = 0 then 0xf4#64 else 0x9c#64)

structure RoundState {base : Addr} (inv : Invocation base) (s : CPU) (remaining : Nat) : Prop where
  pc : s.pc = roundPC base remaining
  stack : s.reg 2 = coreSP inv.cpu
  output : s.reg 9 = (destination inv.cpu).base
  scalar : s.reg 18 = (scalar inv.cpu).base
  counter : s.reg 19 = BitVec.ofNat 64 remaining - 1#64
  memory : LiveMemory inv s
  scalarRead : Readable s.mem (RISCV64.scalar inv.cpu)
  outputWrite : Writable s.mem (destination inv.cpu)
  accumulatorReduced : Reduced s.mem (localRegion inv.cpu .accumulator).base
  accumulatorPoint : Accumulates (pointAt inv.cpu.mem (source inv.cpu).base)
    (scalarAt inv.cpu / 2 ^ remaining) (pointAt s.mem (localRegion inv.cpu .accumulator).base)
  baseReduced : Reduced s.mem (localRegion inv.cpu .base).base
  basePoint : pointAt s.mem (localRegion inv.cpu .base).base = pointAt inv.cpu.mem (source inv.cpu).base
  platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → s.reg r = inv.cpu.reg r
  saved : ∀ p, (spill inv.cpu).Contains p → s.mem.cells p = (savedMemory inv.cpu).cells p
  outer : ∀ p, ¬(RISCV64.stack inv.cpu).Contains p → s.mem.cells p = inv.cpu.mem.cells p

theorem accumulator_base (s : CPU) : (localRegion s .accumulator).base = coreSP s := by
  rw [local_base]
  exact BitVec.add_zero _

theorem spill_valid {base : Addr} (inv : Invocation base) : (spill inv.cpu).Valid :=
  regionSlice_valid _ _ _ (stack_valid inv) (by decide : 880 + 104 ≤ 992)

theorem spill_inside {base : Addr} (inv : Invocation base) (p : Addr)
    (h : (spill inv.cpu).Contains p) : (stack inv.cpu).Contains p :=
  regionSlice_inside _ _ _ (stack_valid inv) (by decide : 880 + 104 ≤ 992) p h

theorem local_apart_spill {base : Addr} (inv : Invocation base) (slot : Local) :
    (localRegion inv.cpu slot).Disjoint (spill inv.cpu) :=
  regionSlices_disjoint _ _ _ _ _ (stack_valid inv) (by cases slot <;> decide) (by decide : 880 + 104 ≤ 992)

theorem nested_apart_spill {base : Addr} (inv : Invocation base) {bytes : Nat} (fit : bytes ≤ 592) :
    (nested inv.cpu bytes).Disjoint (spill inv.cpu) :=
  regionSlices_disjoint _ _ _ _ _ (stack_valid inv) (by omega) (by decide : 880 + 104 ≤ 992)

theorem Reduced.congr {s t : Memory} {r : Region} (v : r.Valid) (bytes : r.bytes = 96)
    (cells : ∀ p, r.Contains p → t.cells p = s.cells p) (start : Reduced s r.base) :
    Reduced t r.base := by
  have x := readonly_field v 0 (by omega) cells
  have y := readonly_field v 32 (by omega) cells
  have z := readonly_field v 64 (by omega) cells
  refine ⟨?_, ?_, ?_⟩
  · rw [BitVec.add_zero] at x
    exact x ▸ start.x
  · exact y ▸ start.y
  · exact z ▸ start.z

theorem point_agree {s t : Memory} {r : Region} (v : r.Valid) (bytes : r.bytes = 96)
    (cells : ∀ p, r.Contains p → t.cells p = s.cells p) :
    pointAt t r.base = pointAt s r.base := by
  have x := readonly_field v 0 (by omega) cells
  have y := readonly_field v 32 (by omega) cells
  have z := readonly_field v 64 (by omega) cells
  rw [BitVec.add_zero] at x
  change montgomeryPoint (ValueAt t r.base) (ValueAt t (r.base + 32#64)) (ValueAt t (r.base + 64#64)) = _
  rw [x,y,z]
  rfl

theorem ChildReturn.keeps_local {base : Addr} {inv : Invocation base} {s t : CPU}
    {pc : Addr} {bytes : Nat} {written : Local} (ret : ChildReturn inv s t pc bytes written)
    (fit : bytes ≤ 592) (stable : Local) (different : written ≠ stable) (p : Addr)
    (hit : (localRegion inv.cpu stable).Contains p) : t.mem.cells p = s.mem.cells p :=
  ret.frame p (fun h => nested_apart_local inv fit stable p ⟨h,hit⟩)
    (fun h => local_apart inv _ _ different p ⟨h,hit⟩)

theorem ChildReturn.keeps_spill {base : Addr} {inv : Invocation base} {s t : CPU}
    {pc : Addr} {bytes : Nat} {written : Local} (ret : ChildReturn inv s t pc bytes written)
    (fit : bytes ≤ 592) (p : Addr) (hit : (spill inv.cpu).Contains p) : t.mem.cells p = s.mem.cells p :=
  ret.frame p (fun h => nested_apart_spill inv fit p ⟨h,hit⟩) (fun h => local_apart_spill inv _ p ⟨h,hit⟩)

end Discv5.Imported.Secp256k1PointMul.RISCV64
