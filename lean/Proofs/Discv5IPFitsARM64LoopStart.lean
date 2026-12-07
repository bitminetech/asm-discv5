import Proofs.Discv5IPFitsARM64Candidate
import Proofs.Discv5IPFitsReference

namespace Discv5.IPFits.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)
open Discv5.Model.Closer.ARM64 (compareFlags compare_zero)

set_option maxRecDepth 5000
set_option maxHeartbeats 1700000

theorem Arguments.write_other {initial s : State} (args : Arguments initial s)
    (r : BitVec 5) (value pc : Address)
    (candidate : (19#5) ≠ r) (bucket : (20#5) ≠ r)
    (excluded : (21#5) ≠ r) (base : (27#5) ≠ r) :
    Arguments initial (writeAt s r value pc) :=
  ⟨(Discv5.Model.NodeCount.ARM64.write_other _ _ _ _ _ candidate).trans args.candidate, (Discv5.Model.NodeCount.ARM64.write_other _ _ _ _ _ bucket).trans args.bucket,
    (Discv5.Model.NodeCount.ARM64.write_other _ _ _ _ _ excluded).trans args.excluded, (Discv5.Model.NodeCount.ARM64.write_other _ _ _ _ _ base).trans args.base⟩

theorem policy_load {initial s : State} (entry : Entry initial) (mem : s.mem = spilled initial)
    (off : Nat) (fit : off + 8 ≤ 40) :
    let address := stateBase initial + 0x808#64 + BitVec.ofNat 64 off
    s.mem.canRead address 8 = true ∧ s.mem.read64 address = initial.mem.read64 address := by
  rw [mem]
  exact policy_word entry off fit

theorem compare_four {initial s : State} (entry : Entry initial) (cursor : Cursor initial 23 s) :
    let t := (s.setPState (compareFlags (s.readReg64 (.gpr 9)) 4)).setPC (sitePC initial.pc 24)
    Replay initial.pc (returnPC initial) s [event initial.pc 23] t ∧ Cursor initial 24 t := by
  have effect : (program initial.pc).evalInst instructions[23]! s =
      (s.setPState (compareFlags (s.readReg64 (.gpr 9)) 4)).setPC (sitePC initial.pc 24) := by
    change (s.setPState (compareFlags (s.readReg64 (.gpr 9)) 4)).setPC (s.pc + 4#64) = _
    rw [cursor.pc, site_add _ 23 24 4#64 (by decide)]
  have obs : observe s instructions[23]! = event initial.pc 23 := by
    change (⟨s.pc, none, none⟩ : Access) = _
    rw [cursor.pc]
    rfl
  exact ⟨cursor.instruction entry effect obs, rfl, cursor.live, cursor.mem, cursor.sp,
    cursor.frame.trans (core_flags s _ _)⟩

def policyTrace (s : State) : List Access :=
  [⟨sitePC s.pc 21, some (candidateBase s + 8#64, 8), none⟩,
    ⟨sitePC s.pc 22, some (stateBase s + 0x818#64, 8), none⟩,
    event s.pc 23, event s.pc 24] ++
    if (candidate s).family = 4 then [] else [⟨sitePC s.pc 25, some (stateBase s + 0x820#64, 8), none⟩]

def startTrace (s : State) : List Access :=
  [event s.pc 26, event s.pc 27, event s.pc 28, event s.pc 29]

theorem policy_prefix {initial s : State} (entry : Entry initial) (cursor : Cursor initial 21 s)
    (args : Arguments initial s) :
    ∃ t trace, Replay initial.pc (returnPC initial) s trace t ∧ Cursor initial 26 t ∧ Arguments initial t ∧
      (t.readReg64 (.gpr 26)).toNat = (policy initial).prefix (candidate initial) ∧ trace.length ≤ 5 ∧ TraceGranted initial trace ∧ trace = policyTrace initial := by
  let family := candidateBase initial + 8#64
  let p4 := stateBase initial + 0x818#64
  have granted : s.mem.canRead family 8 = true := by
    rw [cursor.mem]
    simpa only [family, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      (candidate_word entry 0 (by decide)).1
  obtain ⟨load, c22⟩ := cursor.loadWordAt (j := 22) entry 9 19 8#64 family rfl (by decide)
    (by rw [args.candidate]) granted rfl rfl
  let u := writeAt s 9 (s.mem.read64 family) (sitePC initial.pc 22)
  have argU : Arguments initial u := args.write_scratch 9 _ _ (by decide)
  have address4 : stateBase initial + 0x808#64 + BitVec.ofNat 64 16 = p4 := by
    rw [BitVec.add_assoc]
    rfl
  have reads4 := policy_load entry c22.mem 16 (by decide)
  change u.mem.canRead (stateBase initial + 0x808#64 + BitVec.ofNat 64 16) 8 = true ∧
    u.mem.read64 (stateBase initial + 0x808#64 + BitVec.ofNat 64 16) =
      initial.mem.read64 (stateBase initial + 0x808#64 + BitVec.ofNat 64 16) at reads4
  rw [address4] at reads4
  obtain ⟨ipv4, c23⟩ := c22.loadWordAt (j := 23) entry 26 27 0x818#64 p4 rfl (by decide)
    (by rw [argU.base]) reads4.1 rfl rfl
  let v := writeAt u 26 (u.mem.read64 p4) (sitePC initial.pc 23)
  have argsV : Arguments initial v := argU.write_other 26 _ _ (by decide) (by decide) (by decide) (by decide)
  obtain ⟨cmp, c24⟩ := compare_four entry c23
  let w := (v.setPState (compareFlags (v.readReg64 (.gpr 9)) 4)).setPC (sitePC initial.pc 24)
  have srcFam : (spilled initial).read64 family = (candidate initial).family := congrArg Endpoint.family (candidate_spill entry)
  have fam : v.readReg64 (.gpr 9) = (candidate initial).family := by
    unfold v u
    rw [write_other _ _ _ _ _ (by decide), write_same _ _ _ _ (by decide), cursor.mem]
    exact srcFam
  have branchValue : ConditionHolds .EQ w.pstate = ((candidate initial).family == 4) := by
    change (compareFlags (v.readReg64 (.gpr 9)) 4).z = _
    rw [compare_zero, fam]
    rfl
  have famSafe : ReadGrant initial family 8 := by
    simpa only [candidateLoan, family, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      grant_candidate (off := 0) (width := 8) entry (by decide)
  have p4Safe : ReadGrant initial p4 8 := grant_policy_shift (off := 16) (width := 8) entry (by decide)
  have safe := (TraceGranted.one (caller_read_granted entry 21 famSafe)).append
    ((TraceGranted.one (caller_read_granted entry 22 p4Safe)).append
      ((TraceGranted.plain entry 23).append (TraceGranted.plain entry 24)))
  cases isFour : ((candidate initial).family == 4) with
  | true =>
    obtain ⟨jump, next⟩ := c24.condAt (j := 26) entry .EQ 8 true rfl (branchValue.trans isFour) rfl
    have value : (v.readReg64 (.gpr 26)).toNat = (policy initial).prefix (candidate initial) := by
      unfold v
      rw [write_same _ _ _ _ (by decide), reads4.2]
      simp only [Policy.prefix, isFour, if_true]
      rfl
    exact ⟨_, _, load.append (ipv4.append (cmp.append jump)), next,
      ⟨argsV.candidate, argsV.bucket, argsV.excluded, argsV.base⟩, value, by change 4 ≤ 5; decide, safe, by simp [policyTrace, beq_iff_eq.mp isFour, family, p4, event]⟩
  | false =>
    obtain ⟨jump, c25⟩ := c24.condAt (j := 25) entry .EQ 8 false rfl (branchValue.trans isFour) rfl
    let x := w.setPC (sitePC initial.pc 25)
    let p6 := stateBase initial + 0x820#64
    have eq6 : stateBase initial + 0x808#64 + BitVec.ofNat 64 24 = p6 := by rw [BitVec.add_assoc]; rfl
    have reads6 := policy_load entry c25.mem 24 (by decide)
    change x.mem.canRead (stateBase initial + 0x808#64 + BitVec.ofNat 64 24) 8 = true ∧
      x.mem.read64 (stateBase initial + 0x808#64 + BitVec.ofNat 64 24) =
        initial.mem.read64 (stateBase initial + 0x808#64 + BitVec.ofNat 64 24) at reads6
    rw [eq6] at reads6
    have baseReg : x.readReg64 (.gpr 27) = stateBase initial := argsV.base
    obtain ⟨ipv6, next⟩ := c25.loadWordAt (j := 26) entry 26 27 0x820#64 p6 rfl (by decide)
      (by rw [baseReg]) reads6.1 rfl rfl
    have value : (x.mem.read64 p6).toNat = (policy initial).prefix (candidate initial) := by
      rw [reads6.2]
      simp only [Policy.prefix, isFour, Bool.false_eq_true, if_false]
      rfl
    have argsX : Arguments initial x := ⟨argsV.candidate, argsV.bucket, argsV.excluded, argsV.base⟩
    have p6Safe : ReadGrant initial p6 8 := grant_policy_shift (off := 24) (width := 8) entry (by decide)
    refine ⟨_, _, load.append (ipv4.append (cmp.append (jump.append ipv6))), next,
      argsX.write_other 26 _ _ (by decide) (by decide) (by decide) (by decide), ?_, by change 5 ≤ 5; decide, safe.append (TraceGranted.one (caller_read_granted entry 25 p6Safe)), by
        unfold policyTrace
        rw [if_neg (show (candidate initial).family ≠ (4 : Address) from beq_eq_false_iff_ne.mp isFour)]
        rfl⟩
    rw [write_same _ _ _ _ (by decide)]
    exact value

structure LoopArgs (initial s : State) (i : Nat) (counts : Counts) : Prop where
  args : Arguments initial s
  pointer : s.readReg64 (.gpr 22) = slotBase initial i
  count : s.readReg64 (.gpr 23) = BitVec.ofNat 64 (slots - i)
  tableCount : s.readReg64 (.gpr 24) = BitVec.ofNat 64 counts.1
  bucketCount : s.readReg64 (.gpr 25) = BitVec.ofNat 64 counts.2
  bits : (s.readReg64 (.gpr 26)).toNat = (policy initial).prefix (candidate initial)

theorem start_loop {initial s : State} (entry : Entry initial) (cursor : Cursor initial 26 s)
    (args : Arguments initial s) (bits : (s.readReg64 (.gpr 26)).toNat = (policy initial).prefix (candidate initial)) :
    ∃ t trace, Replay initial.pc (returnPC initial) s trace t ∧ Cursor initial 30 t ∧ LoopArgs initial t 0 (0, 0) ∧
      trace.length = 4 ∧ TraceGranted initial trace ∧ trace = startTrace initial := by
  let base := initial.pc
  obtain ⟨ptr, c27⟩ := cursor.addAt (j := 27) entry 22 27 0x830 rfl (by decide) rfl rfl
  let u := writeAt s 22 (s.readReg64 (.gpr 27) + 0x830#64) (sitePC base 27)
  obtain ⟨count, c28⟩ := c27.constantAt (j := 28) entry 23 442 rfl (by decide) rfl rfl
  let v := writeAt u 23 442 (sitePC base 28)
  obtain ⟨a, c29⟩ := c28.constantAt (j := 29) entry 24 0 rfl (by decide) rfl rfl
  let w := writeAt v 24 0 (sitePC base 29)
  obtain ⟨b, c30⟩ := c29.constantAt (j := 30) entry 25 0 rfl (by decide) rfl rfl
  let t := writeAt w 25 0 (sitePC base 30)
  have argsU : Arguments initial u := args.write_other 22 _ _ (by decide) (by decide) (by decide) (by decide)
  have argsV : Arguments initial v := argsU.write_other 23 _ _ (by decide) (by decide) (by decide) (by decide)
  have argsW : Arguments initial w := argsV.write_other 24 _ _ (by decide) (by decide) (by decide) (by decide)
  have argsT : Arguments initial t := argsW.write_other 25 _ _ (by decide) (by decide) (by decide) (by decide)
  refine ⟨t, _, ptr.append (count.append (a.append b)), c30, ⟨argsT, ?_, rfl, rfl, rfl, bits⟩, rfl,
    (TraceGranted.plain entry 26).append ((TraceGranted.plain entry 27).append
      ((TraceGranted.plain entry 28).append (TraceGranted.plain entry 29))), rfl⟩
  change s.readReg64 (.gpr 27) + 0x830#64 = slotBase initial 0
  rw [args.base]
  simp [slotBase, tableBase]

end Discv5.IPFits.ARM64
