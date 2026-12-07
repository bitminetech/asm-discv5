import Proofs.Discv5ENRTextDecodeRISCV64Publish
import Proofs.Discv5ENRTextDecodeRISCV64Control
import Proofs.Discv5ENRTextDecode

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)

def accumulateShift (s : Machine) (base value : Address) :=
  linear s .x21 (value <<< 6) (base+280#64)

def accumulateJoin (s : Machine) (base value : Address) (sextet : BitVec 6) :=
  linear (accumulateShift s base value) .x21 (push value sextet) (base+284#64)

def accumulateBits (s : Machine) (base value held : Address) (sextet : BitVec 6) :=
  linear (accumulateJoin s base value sextet) .x22 (held+6#64) (base+286#64)

def accumulateThreshold (s : Machine) (base value held : Address) (sextet : BitVec 6) :=
  linear (accumulateBits s base value held sextet) .x17 8 (base+288#64)

def accumulated (s : Machine) (base value held : Address) (sextet : BitVec 6) :=
  let stage := put (accumulateThreshold s base value held sextet) .nextPC (base+292#64)
  if (held+6#64).toNat < 8 then put (put stage .nextPC (base+212#64)) .PC (base+212#64)
  else put stage .PC (base+292#64)

structure AccumulateGrant (p : Placement) (s : Machine) (base value held : Address)
    (sextet : BitVec 6) : Prop where
  start : Cursor p base 90 s
  acc : GPR.x21.get s = some value
  heldReg : GPR.x22.get s = some held
  sextetReg : GPR.x7.get s = some (sextet.zeroExtend 64)
  join : ExecutionBoundary p (accumulateShift s base value) base
  count : ExecutionBoundary p (accumulateJoin s base value sextet) base
  threshold : ExecutionBoundary p (accumulateBits s base value held sextet) base
  branch : ExecutionBoundary p (accumulateThreshold s base value held sextet) base
  aligned : Sail.BitVec.access (base+212#64) 0 = 0#1
  compressed : let stage := put (accumulateThreshold s base value held sextet) .nextPC (base+292#64)
    (currentlyEnabled .Ext_Zca).run stage = .ok true stage

theorem accumulate_observed {p : Placement} {s : Machine} {base value held : Address} {sextet : BitVec 6}
    (h : AccumulateGrant p s base value held sextet) :
    ObservedSteps base s (pcEvents base [278,280,284,286,288]) (accumulated s base value held sextet) := by
  have p90 : sitePC base 90 + BitVec.ofNat 64 (siteAt 90).encoding.width = base+280#64 := by
    change base + 278#64 + 2#64 = _
    rw [BitVec.add_assoc]
    rfl
  have first : (retireWithin base).run s = .ok true (accumulateShift s base value) := by
    have step := shift_at 90 .left .x21 .x21 6 value h.start rfl h.acc
    dsimp only at step
    rw [p90] at step
    exact step
  let a := accumulateShift s base value
  have aPC : a.regs.get? .PC = some (sitePC base 91) := read_put _ _ _
  have v : GPR.x21.get a = some (value <<< 6) := linear_get_same _ _ _ _ (by decide)
  have digit : GPR.x7.get a = some (sextet.zeroExtend 64) :=
    (linear_get_other _ _ _ _ _ (by decide)).trans h.sextetReg
  have p91 : sitePC base 91 + BitVec.ofNat 64 (siteAt 91).encoding.width = base+284#64 := by
    change base + 280#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  have second : (retireWithin base).run a = .ok true (accumulateJoin s base value sextet) := by
    have step := binary_at 91 .join .x21 .x7 .x21 (value <<< 6) (sextet.zeroExtend 64) ⟨h.join,aPC⟩ rfl v digit
    dsimp only at step
    rw [p91] at step
    exact step
  let b := accumulateJoin s base value sextet
  have bPC : b.regs.get? .PC = some (sitePC base 92) := read_put _ _ _
  have count : GPR.x22.get b = some held :=
    (linear_get_other _ _ _ _ _ (by decide)).trans ((linear_get_other _ _ _ _ _ (by decide)).trans h.heldReg)
  have p92 : sitePC base 92 + BitVec.ofNat 64 (siteAt 92).encoding.width = base+286#64 := by
    change base + 284#64 + 2#64 = _
    rw [BitVec.add_assoc]
    rfl
  have third : (retireWithin base).run b = .ok true (accumulateBits s base value held sextet) := by
    have step := addi_at 92 .x22 .x22 6 held ⟨h.count,bPC⟩ rfl count
    dsimp only at step
    rw [p92] at step
    exact step
  let c := accumulateBits s base value held sextet
  have cPC : c.regs.get? .PC = some (sitePC base 93) := read_put _ _ _
  have p93 : sitePC base 93 + BitVec.ofNat 64 (siteAt 93).encoding.width = base+288#64 := by
    change base + 286#64 + 2#64 = _
    rw [BitVec.add_assoc]
    rfl
  have fourth : (retireWithin base).run c = .ok true (accumulateThreshold s base value held sextet) := by
    have step := addi_at 93 .x0 .x17 8 0 ⟨h.threshold,cPC⟩ rfl rfl
    dsimp only at step
    rw [p93] at step
    exact step
  let d := accumulateThreshold s base value held sextet
  have dPC : d.regs.get? .PC = some (sitePC base 94) := read_put _ _ _
  have bits : GPR.x22.get d = some (held+6#64) :=
    (linear_get_other _ _ _ _ _ (by decide)).trans (linear_get_same _ _ _ _ (by decide))
  have eight : GPR.x17.get d = some (8#64) := linear_get_same _ _ _ _ (by decide)
  have target : sitePC base 94 + (-76#13).signExtend 64 = base+212#64 := by
    change base + 288#64 + (-76#64) = _
    rw [BitVec.add_assoc]
    rfl
  have fall : sitePC base 94 + BitVec.ofNat 64 (siteAt 94).encoding.width = base+292#64 := by
    change base + 288#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  have aligned : Sail.BitVec.access (sitePC base 94 + (-76#13).signExtend 64) 0 = 0#1 := by
    rw [target]
    exact h.aligned
  have fifth : (retireWithin base).run d = .ok true (accumulated s base value held sextet) := by
    have step := branch_at 94 .below .x22 .x17 (-76#13) (held+6#64) (8#64) ⟨h.branch,dPC⟩
      rfl bits eight aligned (by dsimp only; rw [fall]; exact h.compressed)
    dsimp only at step
    rw [target,fall] at step
    unfold accumulated
    by_cases short : (held+6#64).toNat < 8
    · rw [if_pos short]
      have test : Guard.below.test (held+6#64) (8#64) = true := decide_eq_true short
      simpa only [test,if_true] using step
    · rw [if_neg short]
      have test : Guard.below.test (held+6#64) (8#64) = false := decide_eq_false short
      simpa only [test,Bool.false_eq_true,if_false] using step
  have aSeen := one_plain 90 h.start.ordinary h.start.pc first rfl
  have bSeen := one_plain 91 h.join aPC second rfl
  have cSeen := one_plain 92 h.count bPC third rfl
  have dSeen := one_plain 93 h.threshold cPC fourth rfl
  have eSeen := one_plain 94 h.branch dPC fifth rfl
  exact aSeen.append (bSeen.append (cSeen.append (dSeen.append eSeen)))

theorem accumulate {p : Placement} {s : Machine} {base value held : Address} {sextet : BitVec 6}
    (h : AccumulateGrant p s base value held sextet) :
    RunsFor base 5 s (accumulated s base value held sextet) :=
  (accumulate_observed h).monitored


private theorem after_threshold_get {s : Machine} {base value held : Address} {sextet : BitVec 6} (r : GPR) :
    r.get (accumulated s base value held sextet) = r.get (accumulateThreshold s base value held sextet) := by
  unfold accumulated
  split <;> simp only [GPR.get_pc,GPR.get_next]

theorem accumulated_value (s : Machine) (base value held : Address) (sextet : BitVec 6) :
    GPR.x21.get (accumulated s base value held sextet) = some (push value sextet) := by
  rw [after_threshold_get]
  have joined : GPR.x21.get (accumulateJoin s base value sextet) = some (push value sextet) :=
    linear_get_same _ _ _ _ (by decide)
  exact (linear_get_other _ _ _ _ _ (by decide)).trans ((linear_get_other _ _ _ _ _ (by decide)).trans joined)

theorem accumulated_held (s : Machine) (base value held : Address) (sextet : BitVec 6) :
    GPR.x22.get (accumulated s base value held sextet) = some (held+6#64) := by
  rw [after_threshold_get]
  exact (linear_get_other _ _ _ _ _ (by decide)).trans (linear_get_same _ _ _ _ (by decide))

theorem accumulated_keeps (s : Machine) (base value held : Address) (sextet : BitVec 6)
    (r : GPR) (a : r ≠ .x21) (b : r ≠ .x22) (c : r ≠ .x17) :
    r.get (accumulated s base value held sextet) = r.get s := by
  rw [after_threshold_get]
  have shifted : r.get (accumulateShift s base value) = r.get s := linear_get_other _ _ _ _ _ a
  have joined : r.get (accumulateJoin s base value sextet) = r.get s :=
    (linear_get_other _ _ _ _ _ a).trans shifted
  have bits : r.get (accumulateBits s base value held sextet) = r.get s :=
    (linear_get_other _ _ _ _ _ b).trans joined
  exact (linear_get_other _ _ _ _ _ c).trans bits

theorem accumulated_pc (s : Machine) (base value held : Address) (sextet : BitVec 6) :
    (accumulated s base value held sextet).regs.get? .PC =
      some (if (held+6#64).toNat < 8 then base+212#64 else base+292#64) := by
  unfold accumulated
  split <;> simp only [*] <;> exact read_put _ _ _

private theorem branched_memory (s : Machine) (fall dest : Address) (test : Prop) [Decidable test] :
    (if test then put (put (put s .nextPC fall) .nextPC dest) .PC dest
      else put (put s .nextPC fall) .PC fall).mem = s.mem := by
  split <;> rfl

theorem accumulated_memory (s : Machine) (base value held : Address) (sextet : BitVec 6) :
    (accumulated s base value held sextet).mem = s.mem := by
  have m1 : (accumulateShift s base value).mem = s.mem :=
    linear_memory s .x21 (value <<< 6) (base+280#64)
  have m2 : (accumulateJoin s base value sextet).mem = (accumulateShift s base value).mem :=
    linear_memory (accumulateShift s base value) .x21 (push value sextet) (base+284#64)
  have m3 : (accumulateBits s base value held sextet).mem = (accumulateJoin s base value sextet).mem :=
    linear_memory (accumulateJoin s base value sextet) .x22 (held+6#64) (base+286#64)
  have m4 : (accumulateThreshold s base value held sextet).mem = (accumulateBits s base value held sextet).mem :=
    linear_memory (accumulateBits s base value held sextet) .x17 8 (base+288#64)
  have m5 : (accumulated s base value held sextet).mem = (accumulateThreshold s base value held sextet).mem :=
    branched_memory (accumulateThreshold s base value held sextet) (base+292#64) (base+212#64) ((held+6#64).toNat < 8)
  exact m5.trans (m4.trans (m3.trans (m2.trans m1)))

end Discv5.ENRTextDecode.RISCV64
