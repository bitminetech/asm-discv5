import Models.Discv5ShellSockaddrRISCV64LinuxFlow

namespace Discv5.ShellSockaddr.RISCV64.Linux

open Discv5.Baseline Discv5.RISCV64.LinuxRAM

set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
set_option Elab.async false
set_option linter.unusedSimpArgs false

private def attach (slot : Slot) (read : Option (Address × Nat)) (write : Option Store) (t : Result) : Result :=
  ⟨t.registers, ⟨slot, read, write⟩ :: t.events⟩

section
variable (m : LinuxMapping) (k : Nat) (rf : Registers)
local notation "ev" => eval m k
local notation "step" => eval m (Nat.succ k)
local notation "src" => rf GPR.a0
local notation "dst" => rf GPR.a2
local notation "putR" => setReg rf

private theorem at0 : step 0 rf =
    (ev 1 (putR .t0 (mappedBytes m (src + 8#64) 8))).map (attach 0 (some (src + 8#64, 8)) none) := rfl
private theorem at1 : step 1 rf =
    (ev 2 (putR .t1 (mappedBytes m (src + 0#64) 8))).map (attach 1 (some (src + 0#64, 8)) none) := rfl
private theorem at2 : step 2 rf = (ev 3 (putR .t2 (rf .t1 &&& 255#64))).map (attach 2 none none) := rfl
private theorem at3 : step 3 rf = (ev 4 (putR .t2 (rf .t2 <<< (8 : Nat)))).map (attach 3 none none) := rfl
private theorem at4 : step 4 rf = (ev 5 (putR .t1 (rf .t1 >>> (8 : Nat)))).map (attach 4 none none) := rfl
private theorem at5 : step 5 rf = (ev 6 (putR .t1 (rf .t1 &&& 255#64))).map (attach 5 none none) := rfl
private theorem at6 : step 6 rf = (ev 7 (putR .t1 (rf .t1 ||| rf .t2))).map (attach 6 none none) := rfl
private theorem at7 : step 7 rf = (ev 8 rf).map (attach 7 none (some ⟨dst + 0#64, 8, rf .zero⟩)) := rfl
private theorem at8 : step 8 rf = (ev 9 rf).map (attach 8 none (some ⟨dst + 8#64, 8, rf .zero⟩)) := rfl
private theorem at9 : step 9 rf = (ev 10 rf).map (attach 9 none (some ⟨dst + 16#64, 8, rf .zero⟩)) := rfl
private theorem at10 : step 10 rf = (ev 11 rf).map (attach 10 none (some ⟨dst + 24#64, 8, rf .zero⟩)) := rfl
private theorem at11 : step 11 rf = (ev 12 (putR .t2 (rf .zero + 4#64))).map (attach 11 none none) := rfl
private theorem at12 : step 12 rf =
    (ev (if (rf .a1 == rf .t2) == false then 21 else 13) rf).map (attach 12 none none) := rfl
private theorem at13 : step 13 rf =
    (ev (if (rf .t0 == rf .t2) == false then 41 else 14) rf).map (attach 13 none none) := rfl
private theorem at14 : step 14 rf = (ev 15 (putR .t2 (rf .zero + 2#64))).map (attach 14 none none) := rfl
private theorem at15 : step 15 rf =
    (ev 16 rf).map (attach 15 none (some ⟨dst + 0#64, 2, (rf .t2).setWidth 16⟩)) := rfl
private theorem at16 : step 16 rf =
    (ev 17 rf).map (attach 16 none (some ⟨dst + 2#64, 2, (rf .t1).setWidth 16⟩)) := rfl
private theorem at17 : step 17 rf =
    (ev 18 (putR .t2 ((mappedBytes m (src + 16#64) 4).zeroExtend 64))).map
      (attach 17 (some (src + 16#64, 4)) none) := rfl
private theorem at18 : step 18 rf =
    (ev 19 rf).map (attach 18 none (some ⟨dst + 4#64, 4, (rf .t2).setWidth 32⟩)) := rfl
private theorem at19 : step 19 rf = (ev 20 (putR .a0 (rf .zero + 16#64))).map (attach 19 none none) := rfl
private theorem at20 : step 20 rf = some ⟨rf, [⟨20, none, none⟩]⟩ := rfl
private theorem at21 : step 21 rf = (ev 22 (putR .t2 (rf .zero + 6#64))).map (attach 21 none none) := rfl
private theorem at22 : step 22 rf =
    (ev (if (rf .a1 == rf .t2) == false then 41 else 23) rf).map (attach 22 none none) := rfl
private theorem at23 : step 23 rf = (ev 24 (putR .t3 (rf .zero + 10#64))).map (attach 23 none none) := rfl
private theorem at24 : step 24 rf =
    (ev 25 rf).map (attach 24 none (some ⟨dst + 0#64, 2, (rf .t3).setWidth 16⟩)) := rfl
private theorem at25 : step 25 rf =
    (ev 26 rf).map (attach 25 none (some ⟨dst + 2#64, 2, (rf .t1).setWidth 16⟩)) := rfl
private theorem at26 : step 26 rf =
    (ev (if (rf .t0 == rf .t2) == false then 33 else 27) rf).map (attach 26 none none) := rfl
private theorem at27 : step 27 rf =
    (ev 28 (putR .t3 (mappedBytes m (src + 16#64) 8))).map (attach 27 (some (src + 16#64, 8)) none) := rfl
private theorem at28 : step 28 rf = (ev 29 rf).map (attach 28 none (some ⟨dst + 8#64, 8, rf .t3⟩)) := rfl
private theorem at29 : step 29 rf =
    (ev 30 (putR .t3 (mappedBytes m (src + 24#64) 8))).map (attach 29 (some (src + 24#64, 8)) none) := rfl
private theorem at30 : step 30 rf = (ev 31 rf).map (attach 30 none (some ⟨dst + 16#64, 8, rf .t3⟩)) := rfl
private theorem at31 : step 31 rf = (ev 32 (putR .a0 (rf .zero + 28#64))).map (attach 31 none none) := rfl
private theorem at32 : step 32 rf = some ⟨rf, [⟨32, none, none⟩]⟩ := rfl
private theorem at33 : step 33 rf = (ev 34 (putR .t2 (rf .zero + 4#64))).map (attach 33 none none) := rfl
private theorem at34 : step 34 rf =
    (ev (if (rf .t0 == rf .t2) == false then 41 else 35) rf).map (attach 34 none none) := rfl
private theorem at35 : step 35 rf =
    (ev 36 (putR .t3 (rf .zero + 0xffffffffffffffff#64))).map (attach 35 none none) := rfl
private theorem at36 : step 36 rf =
    (ev 37 rf).map (attach 36 none (some ⟨dst + 18#64, 2, (rf .t3).setWidth 16⟩)) := rfl
private theorem at37 : step 37 rf =
    (ev 38 (putR .t3 ((mappedBytes m (src + 16#64) 4).zeroExtend 64))).map
      (attach 37 (some (src + 16#64, 4)) none) := rfl
private theorem at38 : step 38 rf =
    (ev 39 rf).map (attach 38 none (some ⟨dst + 20#64, 4, (rf .t3).setWidth 32⟩)) := rfl
private theorem at39 : step 39 rf = (ev 40 (putR .a0 (rf .zero + 28#64))).map (attach 39 none none) := rfl
private theorem at40 : step 40 rf = some ⟨rf, [⟨40, none, none⟩]⟩ := rfl
private theorem at41 : step 41 rf = (ev 42 (putR .a0 (rf .zero + 0#64))).map (attach 41 none none) := rfl
private theorem at42 : step 42 rf = some ⟨rf, [⟨42, none, none⟩]⟩ := rfl
end

attribute [local simp] at0 at1 at2 at3 at4 at5 at6 at7 at8 at9 at10 at11 at12 at13 at14
  at15 at16 at17 at18 at19 at20 at21 at22 at23 at24 at25 at26 at27 at28 at29 at30 at31 at32
  at33 at34 at35 at36 at37 at38 at39 at40 at41 at42

theorem instruction_swap (word : Address) :
    ((((word >>> (8 : Nat)) &&& 255#64) ||| ((word &&& 255#64) <<< (8 : Nat))).setWidth 16) =
      swappedPort word := by
  apply BitVec.eq_of_getLsbD_eq
  intro i inside
  have mask (j : Nat) : (255#64).getLsbD j = decide (j < 8) := by
    change Nat.testBit (2^8 - 1) j = _
    exact Nat.testBit_two_pow_sub_one 8 j
  have v : i < 64 := by omega
  have a : 8 + i < 64 := by omega
  have b : ¬(8 + i) < 8 := by omega
  have c : i - 8 < 8 := by omega
  simp only [swappedPort, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb', mask]
  by_cases low : i < 8 <;> simp [inside, v, a, b, c, low]

private theorem instruction_swap_narrow (word : Address) :
    ((word >>> (8 : Nat)).setWidth 16 &&& 255#16) |||
      ((word.setWidth 16 &&& 255#16) <<< (8 : Nat)) = swappedPort word := by
  simpa using instruction_swap word

def summary (out : Result) : Address × List Footprint := (out.registers .a0, out.events)

theorem eval_expected (m : LinuxMapping) (rf : Registers) (zero : rf .zero = 0#64) :
    (eval m 33 0 rf).map summary =
      some (resultLength (rf .a1) (fields m (rf .a0)).family,
        footprints (rf .a0) (rf .a2) (fields m (rf .a0)) (route (rf .a1) (fields m (rf .a0)).family)) := by
  have bytes : mappedBytes m (rf .a0) 8 = (fields m (rf .a0)).port := rfl
  have tag : mappedBytes m (rf .a0 + 8#64) 8 = (fields m (rf .a0)).family := rfl
  have v4 : mappedBytes m (rf .a0 + 16#64) 4 = (fields m (rf .a0)).ipv4 := rfl
  have lo : mappedBytes m (rf .a0 + 16#64) 8 = (fields m (rf .a0)).ipv6Low := rfl
  have hi : mappedBytes m (rf .a0 + 24#64) 8 = (fields m (rf .a0)).ipv6High := rfl
  by_cases sock4 : rf .a1 = 4#64 <;> by_cases sock6 : rf .a1 = 6#64 <;>
    by_cases tag4 : (fields m (rf .a0)).family = 4#64 <;> by_cases tag6 : (fields m (rf .a0)).family = 6#64
  all_goals
    simp_all [attach, setReg, summary, resultLength, footprints, route, readAt, storeAt, bad,
      instruction_swap, instruction_swap_narrow, bytes, tag, v4, lo, hi]

end Discv5.ShellSockaddr.RISCV64.Linux
