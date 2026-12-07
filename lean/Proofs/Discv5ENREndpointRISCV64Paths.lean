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
    eval m (Nat.succ fuel) 0 rf =
      (eval m fuel 1 (setReg rf .a3 (rf .zero + 0#64))).map (attach ⟨0, none, none⟩) := rfl

private theorem at1 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 1 rf =
      (eval m fuel 2 rf).map (attach ⟨1, none, (some ⟨rf .a1 + 0#64, 8, rf .a3⟩)⟩) := rfl

private theorem at2 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 2 rf =
      (eval m fuel 3 rf).map (attach ⟨2, none, (some ⟨rf .a1 + 8#64, 8, rf .a3⟩)⟩) := rfl

private theorem at3 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 3 rf =
      (eval m fuel 4 rf).map (attach ⟨3, none, (some ⟨rf .a1 + 16#64, 8, rf .a3⟩)⟩) := rfl

private theorem at4 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 4 rf =
      (eval m fuel 5 rf).map (attach ⟨4, none, (some ⟨rf .a1 + 24#64, 8, rf .a3⟩)⟩) := rfl

private theorem at5 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 5 rf =
      (eval m fuel 6 (setReg rf .a2 (mappedBytes m (rf .a0 + 120#64) 8))).map (attach ⟨5, (some (rf .a0 + 120#64, 8)), none⟩) := rfl

private theorem at6 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 6 rf =
      (eval m fuel 7 (setReg rf .a3 (rf .a2 &&& 3#64))).map (attach ⟨6, none, none⟩) := rfl

private theorem at7 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 7 rf =
      (eval m fuel 8 (setReg rf .a4 (rf .zero + 3#64))).map (attach ⟨7, none, none⟩) := rfl

private theorem at8 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 8 rf =
      (eval m fuel (if (rf .a3 == rf .a4) == false then 18 else 9) rf).map (attach ⟨8, none, none⟩) := rfl

private theorem at9 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 9 rf =
      (eval m fuel 10 (setReg rf .a3 (mappedBytes m (rf .a0 + 88#64) 8))).map (attach ⟨9, (some (rf .a0 + 88#64, 8)), none⟩) := rfl

private theorem at10 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 10 rf =
      (eval m fuel (if (rf .a3 == rf .zero) == true then 18 else 11) rf).map (attach ⟨10, none, none⟩) := rfl

private theorem at11 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 11 rf =
      (eval m fuel 12 rf).map (attach ⟨11, none, (some ⟨rf .a1 + 0#64, 8, rf .a3⟩)⟩) := rfl

private theorem at12 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 12 rf =
      (eval m fuel 13 (setReg rf .a3 (rf .zero + 4#64))).map (attach ⟨12, none, none⟩) := rfl

private theorem at13 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 13 rf =
      (eval m fuel 14 rf).map (attach ⟨13, none, (some ⟨rf .a1 + 8#64, 8, rf .a3⟩)⟩) := rfl

private theorem at14 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 14 rf =
      (eval m fuel 15 (setReg rf .a3 ((mappedBytes m (rf .a0 + 80#64) 4).zeroExtend 64))).map (attach ⟨14, (some (rf .a0 + 80#64, 4)), none⟩) := rfl

private theorem at15 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 15 rf =
      (eval m fuel 16 rf).map (attach ⟨15, none, (some ⟨rf .a1 + 16#64, 4, (rf .a3).setWidth 32⟩)⟩) := rfl

private theorem at16 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 16 rf =
      (eval m fuel 17 (setReg rf .a0 (rf .zero + 1#64))).map (attach ⟨16, none, none⟩) := rfl

private theorem at17 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 17 rf =
      some ⟨rf, [⟨17, none, none⟩]⟩ := rfl

private theorem at18 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 18 rf =
      (eval m fuel 19 (setReg rf .a3 (rf .a2 &&& 4#64))).map (attach ⟨18, none, none⟩) := rfl

private theorem at19 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 19 rf =
      (eval m fuel (if (rf .a3 == rf .zero) == true then 37 else 20) rf).map (attach ⟨19, none, none⟩) := rfl

private theorem at20 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 20 rf =
      (eval m fuel 21 (setReg rf .a3 (rf .a2 &&& 8#64))).map (attach ⟨20, none, none⟩) := rfl

private theorem at21 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 21 rf =
      (eval m fuel (if (rf .a3 == rf .zero) == false then 26 else 22) rf).map (attach ⟨21, none, none⟩) := rfl

private theorem at22 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 22 rf =
      (eval m fuel 23 (setReg rf .a3 (rf .a2 &&& 2#64))).map (attach ⟨22, none, none⟩) := rfl

private theorem at23 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 23 rf =
      (eval m fuel (if (rf .a3 == rf .zero) == true then 37 else 24) rf).map (attach ⟨23, none, none⟩) := rfl

private theorem at24 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 24 rf =
      (eval m fuel 25 (setReg rf .a3 (mappedBytes m (rf .a0 + 88#64) 8))).map (attach ⟨24, (some (rf .a0 + 88#64, 8)), none⟩) := rfl

private theorem at25 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 25 rf =
      (eval m fuel 27 rf).map (attach ⟨25, none, none⟩) := rfl

private theorem at26 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 26 rf =
      (eval m fuel 27 (setReg rf .a3 (mappedBytes m (rf .a0 + 112#64) 8))).map (attach ⟨26, (some (rf .a0 + 112#64, 8)), none⟩) := rfl

private theorem at27 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 27 rf =
      (eval m fuel (if (rf .a3 == rf .zero) == true then 37 else 28) rf).map (attach ⟨27, none, none⟩) := rfl

private theorem at28 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 28 rf =
      (eval m fuel 29 rf).map (attach ⟨28, none, (some ⟨rf .a1 + 0#64, 8, rf .a3⟩)⟩) := rfl

private theorem at29 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 29 rf =
      (eval m fuel 30 (setReg rf .a3 (rf .zero + 6#64))).map (attach ⟨29, none, none⟩) := rfl

private theorem at30 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 30 rf =
      (eval m fuel 31 rf).map (attach ⟨30, none, (some ⟨rf .a1 + 8#64, 8, rf .a3⟩)⟩) := rfl

private theorem at31 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 31 rf =
      (eval m fuel 32 (setReg rf .a3 (mappedBytes m (rf .a0 + 96#64) 8))).map (attach ⟨31, (some (rf .a0 + 96#64, 8)), none⟩) := rfl

private theorem at32 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 32 rf =
      (eval m fuel 33 rf).map (attach ⟨32, none, (some ⟨rf .a1 + 16#64, 8, rf .a3⟩)⟩) := rfl

private theorem at33 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 33 rf =
      (eval m fuel 34 (setReg rf .a3 (mappedBytes m (rf .a0 + 104#64) 8))).map (attach ⟨33, (some (rf .a0 + 104#64, 8)), none⟩) := rfl

private theorem at34 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 34 rf =
      (eval m fuel 35 rf).map (attach ⟨34, none, (some ⟨rf .a1 + 24#64, 8, rf .a3⟩)⟩) := rfl

private theorem at35 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 35 rf =
      (eval m fuel 36 (setReg rf .a0 (rf .zero + 1#64))).map (attach ⟨35, none, none⟩) := rfl

private theorem at36 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 36 rf =
      some ⟨rf, [⟨36, none, none⟩]⟩ := rfl

private theorem at37 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 37 rf =
      (eval m fuel 38 (setReg rf .a0 (rf .zero + 0#64))).map (attach ⟨37, none, none⟩) := rfl

private theorem at38 (m : LinuxMapping) (fuel : Nat) (rf : Registers) :
    eval m (Nat.succ fuel) 38 rf =
      some ⟨rf, [⟨38, none, none⟩]⟩ := rfl

def summary (out : Result) : Address × List Footprint := (out.registers .a0, out.events)

set_option maxHeartbeats 2500000 in
theorem eval_expected (m : LinuxMapping) (rf : Registers) (zero : rf .zero = 0#64) :
    (eval m 32 0 rf).map summary =
      some ((reference (fields m (rf .a0))).1,
        footprints (rf .a0) (rf .a1) (fields m (rf .a0)) (route (fields m (rf .a0)))) := by
  have accepted4 (f : RecordFields) : accepts4 f = (route4 f && (f.port4 != 0#64)) := by
    unfold accepts4 route4
    rw [flags4]
  let f := fields m (rf .a0)
  have z2 : (f.presence &&& 4#64 == 0#64) = !f.presence[2] := flag_zero f.presence 2
  have z3 : (f.presence &&& 8#64 == 0#64) = !f.presence[3] := flag_zero f.presence 3
  have z1 : (f.presence &&& 2#64 == 0#64) = !f.presence[1] := flag_zero f.presence 1
  unfold reference
  rw [accepted4]
  by_cases q4 : f.presence &&& 3#64 = 3#64 <;>
  cases q6 : f.presence[2] <;>
  cases specific : f.presence[3] <;>
  cases inherit : f.presence[1] <;>
  by_cases p4 : f.port4 = 0#64 <;>
  by_cases p6 : f.port6 = 0#64
  all_goals
    simp_all [at0, at1, at2, at3, at4, at5, at6, at7, at8, at9, at10, at11, at12, at13, at14,
      at15, at16, at17, at18, at19, at20, at21, at22, at23, at24, at25, at26, at27, at28, at29,
      at30, at31, at32, at33, at34, at35, at36, at37, at38, attach, summary, setReg, footprints,
      route, tail6, portTail, route4, route6, readAt, storeAt, accepts6, selectedPort6, f, fields]

end Discv5.ENREndpoint.RISCV64
