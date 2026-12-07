import Models.Discv5ENREndpointRISCV64Flow
import Proofs.Discv5ENREndpoint

namespace Discv5.ENREndpoint.RISCV64

open Discv5.Baseline Discv5.RISCV64.LinuxRAM

set_option maxHeartbeats 750000
set_option maxRecDepth 4096
set_option Elab.async false

private def attach (event : Footprint) (tail : Result) : Result :=
  ⟨tail.registers, event :: tail.events⟩

private theorem at0 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 0 rf = (eval m fuel 1 (rf)).map (attach ⟨0, none, (some ⟨rf .a1 + 0#64, 8, (rf .zero)⟩)⟩) := rfl

private theorem at1 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 1 rf = (eval m fuel 2 (rf)).map (attach ⟨1, none, (some ⟨rf .a1 + 8#64, 8, (rf .zero)⟩)⟩) := rfl

private theorem at2 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 2 rf = (eval m fuel 3 (rf)).map (attach ⟨2, none, (some ⟨rf .a1 + 16#64, 8, (rf .zero)⟩)⟩) := rfl

private theorem at3 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 3 rf = (eval m fuel 4 (rf)).map (attach ⟨3, none, (some ⟨rf .a1 + 24#64, 8, (rf .zero)⟩)⟩) := rfl

private theorem at4 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 4 rf = (eval m fuel 5 (setReg rf .t0 (mappedBytes m (rf .a0 + 120#64) 8))).map (attach ⟨4, (some (rf .a0 + 120#64, 8)), none⟩) := rfl

private theorem at5 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 5 rf = (eval m fuel 6 (setReg rf .t1 (rf .t0 &&& 3#64))).map (attach ⟨5, none, none⟩) := rfl

private theorem at6 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 6 rf = (eval m fuel 7 (setReg rf .t2 (rf .zero + 3#64))).map (attach ⟨6, none, none⟩) := rfl

private theorem at7 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 7 rf = (eval m fuel (if (rf .t1 == rf .t2) == false then 17 else 8) (rf)).map (attach ⟨7, none, none⟩) := rfl

private theorem at8 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 8 rf = (eval m fuel 9 (setReg rf .t1 (mappedBytes m (rf .a0 + 88#64) 8))).map (attach ⟨8, (some (rf .a0 + 88#64, 8)), none⟩) := rfl

private theorem at9 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 9 rf = (eval m fuel (if (rf .t1 == rf .zero) == true then 17 else 10) (rf)).map (attach ⟨9, none, none⟩) := rfl

private theorem at10 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 10 rf = (eval m fuel 11 (rf)).map (attach ⟨10, none, (some ⟨rf .a1 + 0#64, 8, (rf .t1)⟩)⟩) := rfl

private theorem at11 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 11 rf = (eval m fuel 12 (setReg rf .t1 (rf .zero + 4#64))).map (attach ⟨11, none, none⟩) := rfl

private theorem at12 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 12 rf = (eval m fuel 13 (rf)).map (attach ⟨12, none, (some ⟨rf .a1 + 8#64, 8, (rf .t1)⟩)⟩) := rfl

private theorem at13 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 13 rf = (eval m fuel 14 (setReg rf .t1 (((mappedBytes m (rf .a0 + 80#64) 4).zeroExtend 64)))).map (attach ⟨13, (some (rf .a0 + 80#64, 4)), none⟩) := rfl

private theorem at14 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 14 rf = (eval m fuel 15 (rf)).map (attach ⟨14, none, (some ⟨rf .a1 + 16#64, 4, ((rf .t1).setWidth 32)⟩)⟩) := rfl

private theorem at15 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 15 rf = (eval m fuel 16 (setReg rf .a0 (rf .zero + 1#64))).map (attach ⟨15, none, none⟩) := rfl

private theorem at16 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 16 rf = some ⟨rf, [⟨16, none, none⟩]⟩ := rfl

private theorem at17 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 17 rf = (eval m fuel 18 (setReg rf .t1 (rf .t0 &&& 12#64))).map (attach ⟨17, none, none⟩) := rfl

private theorem at18 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 18 rf = (eval m fuel 19 (setReg rf .t2 (rf .zero + 12#64))).map (attach ⟨18, none, none⟩) := rfl

private theorem at19 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 19 rf = (eval m fuel (if (rf .t1 == rf .t2) == false then 31 else 20) (rf)).map (attach ⟨19, none, none⟩) := rfl

private theorem at20 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 20 rf = (eval m fuel 21 (setReg rf .t1 (mappedBytes m (rf .a0 + 112#64) 8))).map (attach ⟨20, (some (rf .a0 + 112#64, 8)), none⟩) := rfl

private theorem at21 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 21 rf = (eval m fuel (if (rf .t1 == rf .zero) == true then 31 else 22) (rf)).map (attach ⟨21, none, none⟩) := rfl

private theorem at22 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 22 rf = (eval m fuel 23 (rf)).map (attach ⟨22, none, (some ⟨rf .a1 + 0#64, 8, (rf .t1)⟩)⟩) := rfl

private theorem at23 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 23 rf = (eval m fuel 24 (setReg rf .t1 (rf .zero + 6#64))).map (attach ⟨23, none, none⟩) := rfl

private theorem at24 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 24 rf = (eval m fuel 25 (rf)).map (attach ⟨24, none, (some ⟨rf .a1 + 8#64, 8, (rf .t1)⟩)⟩) := rfl

private theorem at25 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 25 rf = (eval m fuel 26 (setReg rf .t1 (mappedBytes m (rf .a0 + 96#64) 8))).map (attach ⟨25, (some (rf .a0 + 96#64, 8)), none⟩) := rfl

private theorem at26 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 26 rf = (eval m fuel 27 (rf)).map (attach ⟨26, none, (some ⟨rf .a1 + 16#64, 8, (rf .t1)⟩)⟩) := rfl

private theorem at27 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 27 rf = (eval m fuel 28 (setReg rf .t1 (mappedBytes m (rf .a0 + 104#64) 8))).map (attach ⟨27, (some (rf .a0 + 104#64, 8)), none⟩) := rfl

private theorem at28 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 28 rf = (eval m fuel 29 (rf)).map (attach ⟨28, none, (some ⟨rf .a1 + 24#64, 8, (rf .t1)⟩)⟩) := rfl

private theorem at29 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 29 rf = (eval m fuel 30 (setReg rf .a0 (rf .zero + 1#64))).map (attach ⟨29, none, none⟩) := rfl

private theorem at30 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 30 rf = some ⟨rf, [⟨30, none, none⟩]⟩ := rfl

private theorem at31 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 31 rf = (eval m fuel 32 (setReg rf .a0 (rf .zero + 0#64))).map (attach ⟨31, none, none⟩) := rfl

private theorem at32 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 32 rf = some ⟨rf, [⟨32, none, none⟩]⟩ := rfl

def summary (out : Result) : Address × List Footprint := (out.registers .a0, out.events)

set_option maxHeartbeats 2500000 in
theorem eval_expected (m : LinuxMapping) (rf : Registers) (zero : rf .zero = 0#64) :
    (eval m 24 0 rf).map summary =
      some ((reference (fields m (rf .a0))).1,
        footprints (rf .a0) (rf .a1) (fields m (rf .a0)) (route (fields m (rf .a0)))) := by
  have accepted4 (f : RecordFields) : accepts4 f = (route4 f && (f.port4 != 0#64)) := by
    unfold accepts4 route4
    rw [flags4]
  have accepted6 (f : RecordFields) : accepts6 f = (route6 f && (f.port6 != 0#64)) := by
    unfold accepts6 route6
    rw [flags6]
  unfold reference
  rw [accepted4, accepted6]
  by_cases q4 : mappedBytes m (rf .a0 + 120#64) 8 &&& 3#64 = 3#64 <;>
  by_cases q6 : mappedBytes m (rf .a0 + 120#64) 8 &&& 12#64 = 12#64 <;>
  by_cases p4 : mappedBytes m (rf .a0 + 88#64) 8 = 0#64 <;>
  by_cases p6 : mappedBytes m (rf .a0 + 112#64) 8 = 0#64
  all_goals
    simp [at0, at1, at2, at3, at4, at5, at6, at7, at8, at9, at10, at11, at12, at13, at14, at15,
      at16, at17, at18, at19, at20, at21, at22, at23, at24, at25, at26, at27, at28, at29, at30, at31,
      at32, attach, summary, setReg, footprints, route, tail6, route4, route6, readAt, storeAt, fields,
      zero, q4, q6, p4, p6]

end Discv5.ENREndpoint.RISCV64
