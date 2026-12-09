import Proofs.Discv5IPFitsRISCV64ScanStart

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
namespace Discv5.IPFits.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)

def SelectKept (s t : Machine) : Prop :=
  ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x5 → r ≠ .x6 → r ≠ .x17 → r ≠ .x24 → t.regs.get? r = s.regs.get? r

theorem chosen4 (pol : Policy) (endpoint : Endpoint) (h : endpoint.family = 4#64) :
    pol.prefix endpoint = pol.ipv4Prefix.toNat := by
  unfold Policy.prefix
  rw [h]
  rfl

theorem chosen6 (pol : Policy) (endpoint : Endpoint) (h : endpoint.family ≠ 4#64) :
    pol.prefix endpoint = pol.ipv6Prefix.toNat := by
  unfold Policy.prefix
  have neq : (endpoint.family == (4 : Word)) = false := by simpa using h
  rw [neq]
  rfl

theorem select_prefix {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 38 s)
    (state : s.regs.get? .x25 = some (stateBase p initial))
    (family : s.regs.get? .x5 = some (candidate p initial).family) :
    ∃ t trace plen, BodyReplay base (returnPC initial) s trace t ∧ Cursor p initial base 48 t ∧
      t.regs.get? .x24 = some plen ∧ (policy p initial).prefix (candidate p initial) = plen.toNat ∧
      SelectKept s t := by
  obtain ⟨u, tr, run, atLoad, ptr, fam, kept⟩ := policy_prefix4_address entry cursor state
  let plen4 := mappedBytes (view p initial) ((stateBase p initial + 0x818#64) + (0 : BitVec 12).signExtend 64) 8
  let v := advanceData u (sitePC base 42) .x24 plen4
  have load := read_policy_prefix4 entry atLoad ptr
  have vf : v.regs.get? .x5 = some (candidate p initial).family :=
    written_read _ _ (by decide) (by decide) (by decide) (fam.trans family)
  let w := advanceData v (sitePC base 43) .x6 4#64
  have constant := family_constant entry load.2
  have wf : w.regs.get? .x5 = some (candidate p initial).family := written_read _ _ (by decide) (by decide) (by decide) vf
  have gate := family_gate entry constant.2 _ wf (written_value _ _ (by decide))
  let f := (candidate p initial).family
  by_cases is4 : f = 4#64
  · rw [if_pos is4] at gate
    let z := advance w (sitePC base 48)
    refine ⟨z, _, plen4, run.append (load.1.append (constant.1.append gate.1)), gate.2, ?_, ?_, ?_⟩
    · unfold z w advance advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      exact written_value _ _ (by decide)
    · have eq : plen4 = (policy p initial).ipv4Prefix := by
        unfold plen4
        rw [show (stateBase p initial + 0x818#64) + (0 : BitVec 12).signExtend 64 = stateBase p initial + 0x818#64 from BitVec.add_zero _]
        rfl
      exact (chosen4 _ _ is4).trans (congrArg BitVec.toNat eq.symm)
    · intro r hpc hn h5 h6 h17 h24
      unfold z w v advance advanceData
      repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn] | rw [read_put_other _ _ _ _ h6] | rw [read_put_other _ _ _ _ h24]
      exact kept r hpc hn h17
  · rw [if_neg is4] at gate
    let z := advance w (sitePC base 44)
    have zs : z.regs.get? .x25 = some (stateBase p initial) := by
      unfold z w v advance advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      exact (kept .x25 (by decide) (by decide) (by decide)).trans state
    obtain ⟨a, tr6, run6, atLoad6, ptr6, _, kept6⟩ := policy_prefix6_address entry gate.2 zs
    let plen6 := mappedBytes (view p initial) ((stateBase p initial + 0x820#64) + (0 : BitVec 12).signExtend 64) 8
    let b := advanceData a (sitePC base 48) .x24 plen6
    have load6 := read_policy_prefix6 entry atLoad6 ptr6
    refine ⟨b, _, plen6, run.append (load.1.append (constant.1.append (gate.1.append (run6.append load6.1)))), load6.2, written_value _ _ (by decide), ?_, ?_⟩
    · have eq : plen6 = (policy p initial).ipv6Prefix := by
        unfold plen6
        rw [show (stateBase p initial + 0x820#64) + (0 : BitVec 12).signExtend 64 = stateBase p initial + 0x820#64 from BitVec.add_zero _]
        rfl
      exact (chosen6 _ _ is4).trans (congrArg BitVec.toNat eq.symm)
    · intro r hpc hn h5 h6 h17 h24
      unfold b advanceData
      repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn] | rw [read_put_other _ _ _ _ h24]
      rw [kept6 r hpc hn h17]
      unfold advance advanceData
      repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn] | rw [read_put_other _ _ _ _ h6] | rw [read_put_other _ _ _ _ h24]
      exact kept r hpc hn h17

end Discv5.IPFits.RISCV64
