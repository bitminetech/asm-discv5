import Proofs.Discv5ShellEndpointLinuxRISCV64Fields

namespace Discv5.ShellEndpoint.LinuxRISCV64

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
local notation "p" => rf GPR.a0
local notation "d" => rf GPR.a1
local notation "putR" => setReg rf

private theorem at0 : step 0 rf = (ev 1 rf).map (attach 0 none (some ⟨d + 0#64, 8, rf .zero⟩)) := rfl
private theorem at1 : step 1 rf = (ev 2 rf).map (attach 1 none (some ⟨d + 8#64, 8, rf .zero⟩)) := rfl
private theorem at2 : step 2 rf = (ev 3 rf).map (attach 2 none (some ⟨d + 16#64, 8, rf .zero⟩)) := rfl
private theorem at3 : step 3 rf = (ev 4 rf).map (attach 3 none (some ⟨d + 24#64, 8, rf .zero⟩)) := rfl
private theorem at4 : step 4 rf =
    (ev 5 (putR .t1 ((mappedBytes m (p + 2#64) 2).zeroExtend 64))).map
      (attach 4 (some (p + 2#64, 2)) none) := rfl
private theorem at5 : step 5 rf = (ev 6 (putR .t2 (rf .t1 &&& 255#64))).map (attach 5 none none) := rfl
private theorem at6 : step 6 rf = (ev 7 (putR .t2 (rf .t2 <<< (8 : Nat)))).map (attach 6 none none) := rfl
private theorem at7 : step 7 rf = (ev 8 (putR .t1 (rf .t1 >>> (8 : Nat)))).map (attach 7 none none) := rfl
private theorem at8 : step 8 rf = (ev 9 (putR .t1 (rf .t1 &&& 255#64))).map (attach 8 none none) := rfl
private theorem at9 : step 9 rf = (ev 10 (putR .t1 (rf .t1 ||| rf .t2))).map (attach 9 none none) := rfl
private theorem at10 : step 10 rf = (ev 11 rf).map (attach 10 none (some ⟨d + 0#64, 8, rf .t1⟩)) := rfl
private theorem at11 : step 11 rf =
    (ev 12 (putR .t0 ((mappedBytes m (p + 0#64) 2).zeroExtend 64))).map
      (attach 11 (some (p + 0#64, 2)) none) := rfl
private theorem at12 : step 12 rf = (ev 13 (putR .t2 (rf .zero + 2#64))).map (attach 12 none none) := rfl
private theorem at13 : step 13 rf =
    (ev (if (rf .t0 == rf .t2) == false then 16 else 14) rf).map (attach 13 none none) := rfl
private theorem at14 : step 14 rf =
    (ev 15 (putR .t3 ((mappedBytes m (p + 4#64) 4).zeroExtend 64))).map (attach 14 (some (p + 4#64, 4)) none) := rfl
private theorem at15 : step 15 rf = (ev 27 rf).map (attach 15 none none) := rfl
private theorem at16 : step 16 rf = (ev 17 (putR .t2 (rf .zero + 10#64))).map (attach 16 none none) := rfl
private theorem at17 : step 17 rf =
    (ev (if (rf .t0 == rf .t2) == false then 40 else 18) rf).map (attach 17 none none) := rfl
private theorem at18 : step 18 rf =
    (ev 19 (putR .t3 (mappedBytes m (p + 8#64) 8))).map (attach 18 (some (p + 8#64, 8)) none) := rfl
private theorem at19 : step 19 rf =
    (ev 20 (putR .t4 ((mappedBytes m (p + 16#64) 2).zeroExtend 64))).map (attach 19 (some (p + 16#64, 2)) none) := rfl
private theorem at20 : step 20 rf = (ev 21 (putR .t3 (rf .t3 ||| rf .t4))).map (attach 20 none none) := rfl
private theorem at21 : step 21 rf =
    (ev (if (rf .t3 == rf .zero) == false then 32 else 22) rf).map (attach 21 none none) := rfl
private theorem at22 : step 22 rf =
    (ev 23 (putR .t4 ((mappedBytes m (p + 18#64) 2).zeroExtend 64))).map (attach 22 (some (p + 18#64, 2)) none) := rfl
private theorem at23 : step 23 rf = (ev 24 (putR .t2 65536#64)).map (attach 23 none none) := rfl
private theorem at24 : step 24 rf = (ev 25 (putR .t2 (rf .t2 + 0xffffffffffffffff#64))).map (attach 24 none none) := rfl
private theorem at25 : step 25 rf =
    (ev (if (rf .t4 == rf .t2) == false then 32 else 26) rf).map (attach 25 none none) := rfl
private theorem at26 : step 26 rf =
    (ev 27 (putR .t3 ((mappedBytes m (p + 20#64) 4).zeroExtend 64))).map (attach 26 (some (p + 20#64, 4)) none) := rfl
private theorem at27 : step 27 rf =
    (ev 28 rf).map (attach 27 none (some ⟨d + 16#64, 4, (rf .t3).setWidth 32⟩)) := rfl
private theorem at28 : step 28 rf = (ev 29 (putR .t2 (rf .zero + 4#64))).map (attach 28 none none) := rfl
private theorem at29 : step 29 rf = (ev 30 rf).map (attach 29 none (some ⟨d + 8#64, 8, rf .t2⟩)) := rfl
private theorem at30 : step 30 rf = (ev 31 (putR .a0 (rf .zero + 1#64))).map (attach 30 none none) := rfl
private theorem at31 : step 31 rf = some ⟨rf, [⟨31, none, none⟩]⟩ := rfl
private theorem at32 : step 32 rf =
    (ev 33 (putR .t3 (mappedBytes m (p + 8#64) 8))).map (attach 32 (some (p + 8#64, 8)) none) := rfl
private theorem at33 : step 33 rf = (ev 34 rf).map (attach 33 none (some ⟨d + 16#64, 8, rf .t3⟩)) := rfl
private theorem at34 : step 34 rf =
    (ev 35 (putR .t3 (mappedBytes m (p + 16#64) 8))).map (attach 34 (some (p + 16#64, 8)) none) := rfl
private theorem at35 : step 35 rf = (ev 36 rf).map (attach 35 none (some ⟨d + 24#64, 8, rf .t3⟩)) := rfl
private theorem at36 : step 36 rf = (ev 37 (putR .t2 (rf .zero + 6#64))).map (attach 36 none none) := rfl
private theorem at37 : step 37 rf = (ev 38 rf).map (attach 37 none (some ⟨d + 8#64, 8, rf .t2⟩)) := rfl
private theorem at38 : step 38 rf = (ev 39 (putR .a0 (rf .zero + 1#64))).map (attach 38 none none) := rfl
private theorem at39 : step 39 rf = some ⟨rf, [⟨39, none, none⟩]⟩ := rfl
private theorem at40 : step 40 rf = (ev 41 (putR .a0 (rf .zero + 0#64))).map (attach 40 none none) := rfl
private theorem at41 : step 41 rf = some ⟨rf, [⟨41, none, none⟩]⟩ := rfl
end

attribute [local simp] at0 at1 at2 at3 at4 at5 at6 at7 at8 at9
  at10 at11 at12 at13 at14 at15 at16 at17 at18 at19 at20 at21
  at22 at23 at24 at25 at26 at27 at28 at29 at30 at31 at32 at33
  at34 at35 at36 at37 at38 at39 at40 at41

def summary (out : Result) : Address × List Footprint := (out.registers .a0, out.events)

theorem eval_expected (m : LinuxMapping) (rf : Registers) (zero : rf .zero = 0#64) :
    (eval m 32 0 rf).map summary =
      some ((reference (fields m (rf .a0))).1,
        footprints (rf .a0) (rf .a1) (fields m (rf .a0)) (route (fields m (rf .a0)))) := by
  let f := fields m (rf .a0)
  have family : (mappedBytes m (rf .a0) 2).zeroExtend 64 = f.family.zeroExtend 64 := rfl
  have family4 : (f.family.zeroExtend 64 == 2#64) = (f.family == 2#16) := by
    exact zeroExtendBEq f.family 2#16
  have family6 : (f.family.zeroExtend 64 == 10#64) = (f.family == 10#16) := by
    exact zeroExtendBEq f.family 10#16
  have ⟨part0, part2, part4⟩ := halves m (rf .a0 + 16#64)
  simp only [BitVec.add_assoc, show 16#64 + 2#64 = 18#64 from rfl,
    show 16#64 + 4#64 = 20#64 from rfl] at part2 part4
  change mappedBytes m (rf .a0 + 16#64) 2 = f.ipv6High.truncate 16 at part0
  change mappedBytes m (rf .a0 + 18#64) 2 = f.ipv6High.extractLsb' 16 16 at part2
  change mappedBytes m (rf .a0 + 20#64) 4 = f.ipv6High.extractLsb' 32 32 at part4
  have prefixMatch := prefixOr f
  have low : mappedBytes m (rf .a0 + 8#64) 8 = f.ipv6Low := rfl
  have high : mappedBytes m (rf .a0 + 16#64) 8 = f.ipv6High := rfl
  have v4Word : mappedBytes m (rf .a0 + 4#64) 4 = f.ipv4 := rfl
  have prefixBranch :
      (f.ipv6Low = 0#64 → (f.ipv6High.truncate 16).zeroExtend 64 ≠ 0#64) ↔ zeroPrefix f = false := by
    rw [← prefixMatch]
    generalize f.ipv6Low = first
    generalize (f.ipv6High.truncate 16).zeroExtend 64 = tail
    by_cases low : first = 0#64 <;> by_cases high : tail = 0#64 <;>
      simp [BitVec.or_eq_zero_iff, low, high]
  have tag : ((f.ipv6High.extractLsb' 16 16).zeroExtend 64 == 65535#64) =
      (f.ipv6High.extractLsb' 16 16 == 65535#16) := by
    exact zeroExtendBEq (f.ipv6High.extractLsb' 16 16) 65535#16
  have port := portSwap m (rf .a0)
  change _ = Discv5.ENREndpoint.nativePort (udpPort f) at port
  rw [reference_words, mappedCheck]
  by_cases addr4 : f.family = 2#16
  · simp_all [attach, setReg, summary, footprints,
      route, ipv4Tail, readAt, storeAt, zero, family, family4, addr4, port, v4Word, f]
  by_cases addr6 : f.family = 10#16
  · cases prefixZero : zeroPrefix f <;> by_cases mapped : f.ipv6High.extractLsb' 16 16 = 65535#16
    all_goals
      simp_all [attach, setReg, summary, footprints, route, tail6,
        ipv4Tail, ipv6Tail, readAt, storeAt, zero, family, family4, family6, addr4, addr6, port,
        part0, part2, part4, low, high, prefixMatch, prefixBranch, tag, prefixZero, mapped, f]
  simp_all [attach, setReg, summary, footprints, route,
    readAt, storeAt, zero, family, family4, family6, addr4, addr6, port, f]

end Discv5.ShellEndpoint.LinuxRISCV64
