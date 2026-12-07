import Proofs.Discv5ENRTextDecodeRISCV64ValidateLoop

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement codeView)

def decodedCount (length : Address) := (length * 3#64) >>> 2

theorem decoded_count_value (length : Address) (fit : length.toNat < 2^62) :
    (decodedCount length).toNat = 3 * length.toNat / 4 := by
  unfold decodedCount
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_mul,Nat.shiftRight_eq_div_pow]
  change (length.toNat * 3 % 2^64) / 4 = 3 * length.toNat / 4
  rw [Nat.mod_eq_of_lt (by omega),Nat.mul_comm length.toNat]

def afterCapacityLiteral (s : Machine) (base : Address) :=
  linear s .x5 3 (base+434#64)

def afterCapacityMultiply (s : Machine) (base length : Address) :=
  linear (afterCapacityLiteral s base) .x5 (length*3#64) (base+438#64)

def afterCapacityBounce (s : Machine) (base length : Address) :=
  let m := afterCapacityMultiply s base length
  put (put (put m .nextPC (base+440#64)) .nextPC (base+180#64)) .PC (base+180#64)

def afterCapacityCount (s : Machine) (base length : Address) :=
  linear (afterCapacityBounce s base length) .x5 (decodedCount length) (base+184#64)

def afterCapacityStatus (s : Machine) (base length : Address) :=
  linear (afterCapacityCount s base length) .x10 1 (base+186#64)

structure CapacityCountGrant (p : Placement) (s : Machine) (base length : Address) : Prop where
  start : Cursor p base 141 s
  count : GPR.x19.get s = some length
  multiply : ExecutionBoundary p (afterCapacityLiteral s base) base
  bounce : ExecutionBoundary p (afterCapacityMultiply s base length) base
  bounceAligned : Sail.BitVec.access (base+180#64) 0 = 0#1
  bounceCompressed : let m := put (afterCapacityMultiply s base length) .nextPC (base+440#64)
    (currentlyEnabled .Ext_Zca).run m = .ok true m
  shift : ExecutionBoundary p (afterCapacityBounce s base length) base
  status : ExecutionBoundary p (afterCapacityCount s base length) base

theorem capacity_count_observed {p : Placement} {s : Machine} {base length : Address}
    (h : CapacityCountGrant p s base length) :
    ObservedSteps base s (pcEvents base [432,434,438,180,184]) (afterCapacityStatus s base length) := by
  have p57 : sitePC base 141 + BitVec.ofNat 64 (siteAt 141).encoding.width = base+434#64 := by
    change base + 432#64 + 2#64 = _
    rw [BitVec.add_assoc]
    rfl
  have p58 : sitePC base 142 + BitVec.ofNat 64 (siteAt 142).encoding.width = base+438#64 := by
    change base + 434#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  have p59 : sitePC base 59 + BitVec.ofNat 64 (siteAt 59).encoding.width = base+184#64 := by
    change base + 180#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  have p60 : sitePC base 60 + BitVec.ofNat 64 (siteAt 60).encoding.width = base+186#64 := by
    change base + 184#64 + 2#64 = _
    rw [BitVec.add_assoc]
    rfl
  have first : (retireWithin base).run s = .ok true (afterCapacityLiteral s base) := by
    have step := addi_at 141 .x0 .x5 3 0 h.start rfl rfl
    dsimp only at step
    rw [p57] at step
    exact step
  let a := afterCapacityLiteral s base
  have index : GPR.x19.get a = some length :=
    (linear_get_other _ _ _ _ _ (by decide)).trans h.count
  have three : GPR.x5.get a = some 3 := linear_get_same _ _ _ _ (by decide)
  have aPC : a.regs.get? .PC = some (sitePC base 142) := read_put _ _ _
  have second : (retireWithin base).run a = .ok true (afterCapacityMultiply s base length) := by
    have step := multiply_at 142 .x19 .x5 .x5 length 3 ⟨h.multiply,aPC⟩ rfl index three
    dsimp only at step
    rw [p58] at step
    exact step
  let m := afterCapacityMultiply s base length
  have atJump : m.regs.get? .PC = some (sitePC base 143) := read_put _ _ _
  have fall : sitePC base 143 + BitVec.ofNat 64 (siteAt 143).encoding.width = base+440#64 := by
    change base + 438#64 + 2#64 = _
    rw [BitVec.add_assoc]
    rfl
  have target : sitePC base 143 + ((-258 : BitVec 21)).signExtend 64 = base+180#64 := by
    change base + 438#64 + (-258#64) = _
    rw [BitVec.add_assoc]
    rfl
  have bounced : (retireWithin base).run m = .ok true (afterCapacityBounce s base length) := by
    have compressed : (currentlyEnabled .Ext_Zca).run (put m .nextPC
        (sitePC base 143 + BitVec.ofNat 64 (siteAt 143).encoding.width)) =
        .ok true (put m .nextPC (sitePC base 143 + BitVec.ofNat 64 (siteAt 143).encoding.width)) := by
      rw [fall]
      exact h.bounceCompressed
    have step := jump_at 143 (-258) ⟨h.bounce, atJump⟩ rfl (target.symm ▸ h.bounceAligned) compressed
    dsimp only at step
    rw [fall,target] at step
    exact step
  let b := afterCapacityBounce s base length
  have product : GPR.x5.get b = some (length*3#64) := by
    unfold b afterCapacityBounce
    rw [GPR.get_pc, GPR.get_next, GPR.get_next]
    exact linear_get_same _ _ _ _ (by decide)
  have bPC : b.regs.get? .PC = some (sitePC base 59) := read_put _ _ _
  have third : (retireWithin base).run b = .ok true (afterCapacityCount s base length) := by
    have step := shift_at 59 .right .x5 .x5 2 (length*3#64) ⟨h.shift,bPC⟩ rfl product
    dsimp only at step
    rw [p59] at step
    exact step
  let c := afterCapacityCount s base length
  have cPC : c.regs.get? .PC = some (sitePC base 60) := read_put _ _ _
  have fourth : (retireWithin base).run c = .ok true (afterCapacityStatus s base length) := by
    have step := addi_at 60 .x0 .x10 1 0 ⟨h.status,cPC⟩ rfl rfl
    dsimp only at step
    rw [p60] at step
    exact step
  have aSeen := one_plain 141 h.start.ordinary h.start.pc first rfl
  have bSeen := one_plain 142 h.multiply aPC second rfl
  have jumpSeen := one_plain 143 h.bounce atJump bounced rfl
  have cSeen := one_plain 59 h.shift bPC third rfl
  have dSeen := one_plain 60 h.status cPC fourth rfl
  exact aSeen.append (bSeen.append (jumpSeen.append (cSeen.append dSeen)))

theorem capacity_count {p : Placement} {s : Machine} {base length : Address}
    (h : CapacityCountGrant p s base length) :
    RunsFor base 5 s (afterCapacityStatus s base length) :=
  (capacity_count_observed h).monitored


def capacityLoaded (s : Machine) (base capacity : Address) :=
  linear s .x6 capacity (base+190#64)

def capacityHeader (s : Machine) (base capacity : Address) :=
  linear (capacityLoaded s base capacity) .x17 24 (base+192#64)

def capacityBranch (s : Machine) (base : Address) (fall : Address) (below : Bool) :=
  let stage := put s .nextPC fall
  if below then put (put stage .nextPC (base+326#64)) .PC (base+326#64)
  else put stage .PC fall

def capacityFirst (s : Machine) (base capacity : Address) :=
  capacityBranch (capacityHeader s base capacity) base (base+196#64) (decide (capacity.toNat < 24))

def capacityPayload (s : Machine) (base capacity : Address) :=
  linear (capacityFirst s base capacity) .x6 (capacity-24#64) (base+198#64)

def capacityFinal (s : Machine) (base capacity needed : Address) :=
  if capacity.toNat < 24 then capacityFirst s base capacity
  else capacityBranch (capacityPayload s base capacity) base (base+202#64)
    (decide ((capacity-24#64).toNat < needed.toNat))

structure CapacityGrant (p : Placement) (s : Machine) (base output capacity : Address) : Prop where
  load : Cursor p base 61 s
  ptr : GPR.x18.get s = some output
  valid : output.toNat % 8 = 0
  read : ReadBoundary p (put s .nextPC (base+190#64)) output 8
  observed : mappedBytes (codeView p (put s .nextPC (base+190#64))) output 8 = capacity
  constant : ExecutionBoundary p (capacityLoaded s base capacity) base
  header : ExecutionBoundary p (capacityHeader s base capacity) base
  align : Sail.BitVec.access (base+326#64) 0 = 0#1
  headerZca : let stage := put (capacityHeader s base capacity) .nextPC (base+196#64)
    (currentlyEnabled .Ext_Zca).run stage = .ok true stage
  subtract : 24 ≤ capacity.toNat → ExecutionBoundary p (capacityFirst s base capacity) base
  payload : 24 ≤ capacity.toNat → ExecutionBoundary p (capacityPayload s base capacity) base
  payloadZca : 24 ≤ capacity.toNat → let stage := put (capacityPayload s base capacity) .nextPC (base+202#64)
    (currentlyEnabled .Ext_Zca).run stage = .ok true stage

theorem guard_capacity_room (capacity needed : Address) (valid : 24 ≤ capacity.toNat) :
    (capacity-24#64).toNat < needed.toNat ↔ capacity.toNat < 24 + needed.toNat := by
  have hi := capacity.isLt
  simp only [BitVec.toNat_sub,BitVec.toNat_ofNat]
  omega

theorem capacity_branch_keeps (s : Machine) (base fall : Address) (below : Bool) (r : GPR) :
    r.get (capacityBranch s base fall below) = r.get s := by
  unfold capacityBranch
  split <;> simp only [GPR.get_next,GPR.get_pc]

theorem capacity_branch_mem (s : Machine) (base fall : Address) (below : Bool) :
    (capacityBranch s base fall below).mem = s.mem := by
  unfold capacityBranch
  split <;> rfl

private theorem capacity_branch_pc (s : Machine) (base fall : Address) (below : Bool) :
    (capacityBranch s base fall below).regs.get? .PC = some (if below then base+326#64 else fall) := by
  unfold capacityBranch
  split <;> simp only [*] <;> exact read_put _ _ _


theorem capacity_header_observed {p : Placement} {s : Machine} {base output capacity : Address}
    (h : CapacityGrant p s base output capacity) :
    ObservedSteps base s ([dataReadEvent base 186 output 8] ++ pcEvents base [190,192]) (capacityFirst s base capacity) := by
  have p61 : sitePC base 61 + BitVec.ofNat 64 (siteAt 61).encoding.width = base+190#64 := by
    change base + 186#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  have ptr : GPR.x18.get (put s .nextPC (base+190#64)) = some output :=
    (GPR.get_next _ _ _).trans h.ptr
  have loaded := loadWord_from_grant h.read .x18 0 ptr (BitVec.add_zero _) h.valid
  rw [h.observed] at loaded
  have first : (retireWithin base).run s = .ok true (capacityLoaded s base capacity) := by
    have step := word_load_at 61 .x18 .x6 0 capacity h.load rfl (by
      dsimp only
      rw [p61]
      exact loaded)
    dsimp only at step
    rw [p61] at step
    exact step
  let a := capacityLoaded s base capacity
  have apc : a.regs.get? .PC = some (sitePC base 62) := read_put _ _ _
  have second : (retireWithin base).run a = .ok true (capacityHeader s base capacity) := by
    have p62 : sitePC base 62 + BitVec.ofNat 64 (siteAt 62).encoding.width = base+192#64 := by
      change base + 190#64 + 2#64 = _
      rw [BitVec.add_assoc]
      rfl
    have step := addi_at 62 .x0 .x17 24 0 ⟨h.constant,apc⟩ rfl rfl
    dsimp only at step
    rw [p62] at step
    exact step
  let b := capacityHeader s base capacity
  have bpc : b.regs.get? .PC = some (sitePC base 63) := read_put _ _ _
  have count : GPR.x6.get b = some capacity :=
    (linear_get_other _ _ _ _ _ (by decide)).trans (linear_get_same _ _ _ _ (by decide))
  have literal : GPR.x17.get b = some 24 := linear_get_same _ _ _ _ (by decide)
  have target : sitePC base 63 + (134#13).signExtend 64 = base+326#64 := by
    change base + 192#64 + 134#64 = _
    rw [BitVec.add_assoc]
    rfl
  have fall : sitePC base 63 + BitVec.ofNat 64 (siteAt 63).encoding.width = base+196#64 := by
    change base + 192#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  have aligned : Sail.BitVec.access (sitePC base 63 + (134#13).signExtend 64) 0 = 0#1 := by
    rw [target]
    exact h.align
  have branch := branch_at 63 .below .x6 .x17 (134#13) capacity 24 ⟨h.header,bpc⟩ rfl count literal aligned (by
    dsimp only
    rw [fall]
    exact h.headerZca)
  dsimp only at branch
  rw [target,fall] at branch
  have third : (retireWithin base).run b = .ok true (capacityFirst s base capacity) := by
    unfold capacityFirst capacityBranch
    have test : Guard.below.test capacity 24 = decide (capacity.toNat < 24) := rfl
    rw [test] at branch
    by_cases lt : capacity.toNat < 24
    · simpa only [lt,decide_true,if_true] using branch
    · simpa only [lt,decide_false,Bool.false_eq_true,if_false] using branch
  have aSeen := one_observed 61 h.load.ordinary h.load.pc first
  have observed := scalar_read_event (s:=s) (base:=base) (i:=61) (src:=.x18) (dst:=GPR.x6.index)
    (imm:=0#12) (unsigned:=false) (width:=8) rfl h.ptr
  change scalarAccess s (sitePC base 61) (siteAt 61).encoding.width (siteAt 61).scalar =
    dataReadEvent base 186 (output+0#64) 8 at observed
  rw [BitVec.add_zero] at observed
  rw [observed] at aSeen
  have bSeen := one_plain 62 h.constant apc second rfl
  have cSeen := one_plain 63 h.header bpc third rfl
  exact aSeen.append (bSeen.append cSeen)

theorem capacity_header {p : Placement} {s : Machine} {base output capacity : Address}
    (h : CapacityGrant p s base output capacity) :
    RunsFor base 3 s (capacityFirst s base capacity) :=
  (capacity_header_observed h).monitored

theorem capacity_payload_observed {p : Placement} {s : Machine} {base output capacity needed : Address}
    (h : CapacityGrant p s base output capacity) (fit : 24 ≤ capacity.toNat)
    (decoded : GPR.x5.get s = some needed) :
    ObservedSteps base (capacityFirst s base capacity) (pcEvents base [196,198])
      (capacityFinal s base capacity needed) := by
  let a := capacityFirst s base capacity
  have notLess : ¬ capacity.toNat < 24 := by omega
  have apc : a.regs.get? .PC = some (sitePC base 64) := by
    have pc := capacity_branch_pc (capacityHeader s base capacity) base (base+196#64) (decide (capacity.toNat < 24))
    change (capacityBranch (capacityHeader s base capacity) base (base+196#64)
      (decide (capacity.toNat < 24))).regs.get? .PC = some (base+196#64)
    simpa only [notLess,decide_false,Bool.false_eq_true,if_false] using pc
  have count : GPR.x6.get a = some capacity :=
    (capacity_branch_keeps _ _ _ _ _).trans
      ((linear_get_other _ _ _ _ _ (by decide)).trans (linear_get_same _ _ _ _ (by decide)))
  have p64 : sitePC base 64 + BitVec.ofNat 64 (siteAt 64).encoding.width = base+198#64 := by
    change base + 196#64 + 2#64 = _
    rw [BitVec.add_assoc]
    rfl
  have first : (retireWithin base).run a = .ok true (capacityPayload s base capacity) := by
    have step := addi_at 64 .x6 .x6 (-24) capacity ⟨h.subtract fit,apc⟩ rfl count
    dsimp only at step
    rw [p64] at step
    have sub : capacity + ((-24 : BitVec 12).signExtend 64) = capacity - 24#64 := by
      rw [BitVec.sub_eq_add_neg]
      rfl
    rw [sub] at step
    exact step
  let b := capacityPayload s base capacity
  have bpc : b.regs.get? .PC = some (sitePC base 65) := read_put _ _ _
  have remaining : GPR.x6.get b = some (capacity-24#64) := linear_get_same _ _ _ _ (by decide)
  have kept : GPR.x5.get b = some needed := by
    have literal : GPR.x5.get (capacityLoaded s base capacity) = some needed :=
      (linear_get_other _ _ _ _ _ (by decide)).trans decoded
    have header : GPR.x5.get (capacityHeader s base capacity) = some needed :=
      (linear_get_other _ _ _ _ _ (by decide)).trans literal
    exact (linear_get_other _ _ _ _ _ (by decide)).trans ((capacity_branch_keeps _ _ _ _ _).trans header)
  have target : sitePC base 65 + (128#13).signExtend 64 = base+326#64 := by
    change base + 198#64 + 128#64 = _
    rw [BitVec.add_assoc]
    rfl
  have fall : sitePC base 65 + BitVec.ofNat 64 (siteAt 65).encoding.width = base+202#64 := by
    change base + 198#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  have aligned : Sail.BitVec.access (sitePC base 65 + (128#13).signExtend 64) 0 = 0#1 := by
    rw [target]
    exact h.align
  have branch := branch_at 65 .below .x6 .x5 (128#13) (capacity-24#64) needed
    ⟨h.payload fit,bpc⟩ rfl remaining kept aligned (by
      dsimp only
      rw [fall]
      exact h.payloadZca fit)
  dsimp only at branch
  rw [target,fall] at branch
  have second : (retireWithin base).run b = .ok true (capacityFinal s base capacity needed) := by
    unfold capacityFinal
    rw [if_neg notLess]
    unfold capacityBranch
    have test : Guard.below.test (capacity-24#64) needed =
        decide ((capacity-24#64).toNat < needed.toNat) := rfl
    rw [test] at branch
    by_cases lt : (capacity-24#64).toNat < needed.toNat
    · simpa only [lt,decide_true,if_true] using branch
    · simpa only [lt,decide_false,Bool.false_eq_true,if_false] using branch
  have fst := one_plain 64 (h.subtract fit) apc first rfl
  have snd := one_plain 65 (h.payload fit) bpc second rfl
  exact fst.append snd

theorem capacity_payload {p : Placement} {s : Machine} {base output capacity needed : Address}
    (h : CapacityGrant p s base output capacity) (fit : 24 ≤ capacity.toNat) (decoded : GPR.x5.get s = some needed) :
    RunsFor base 2 (capacityFirst s base capacity) (capacityFinal s base capacity needed) :=
  (capacity_payload_observed h fit decoded).monitored


theorem capacity_test {p : Placement} {s : Machine} {base output capacity needed : Address}
    (h : CapacityGrant p s base output capacity) (decoded : GPR.x5.get s = some needed) :
    let final := capacityFinal s base capacity needed
    (∃ steps ≤ 5, RunsFor base steps s final) ∧ final.mem = s.mem ∧
      final.regs.get? .PC =
        some (if capacity.toNat < 24 + needed.toNat then base+326#64 else base+202#64) := by
  intro final
  have header := capacity_header h
  have m0 : (capacityLoaded s base capacity).mem = s.mem := linear_memory _ _ _ _
  have m1 : (capacityHeader s base capacity).mem = s.mem := (linear_memory _ _ _ _).trans m0
  have m2 : (capacityFirst s base capacity).mem = s.mem :=
    (capacity_branch_mem _ _ _ _).trans m1
  change (∃ steps ≤ 5, RunsFor base steps s (capacityFinal s base capacity needed)) ∧
    (capacityFinal s base capacity needed).mem = s.mem ∧
    (capacityFinal s base capacity needed).regs.get? .PC =
      some (if capacity.toNat < 24 + needed.toNat then base+326#64 else base+202#64)
  by_cases short : capacity.toNat < 24
  · unfold capacityFinal
    rw [if_pos short,if_pos (show capacity.toNat < 24 + needed.toNat by omega)]
    have pc := capacity_branch_pc (capacityHeader s base capacity) base (base+196#64)
      (decide (capacity.toNat < 24))
    exact ⟨⟨3,by decide,header⟩,m2,by
      unfold capacityFirst
      simpa only [short,decide_true,if_true] using pc⟩
  · have room := capacity_payload h (by omega) decoded
    have m3 : (capacityPayload s base capacity).mem = s.mem := (linear_memory _ _ _ _).trans m2
    have m4 : (capacityFinal s base capacity needed).mem = s.mem := by
      unfold capacityFinal
      rw [if_neg short]
      exact (capacity_branch_mem _ _ _ _).trans m3
    refine ⟨⟨5,by decide,header.trans room⟩,m4,?_⟩
    unfold capacityFinal
    rw [if_neg short]
    have pc := capacity_branch_pc (capacityPayload s base capacity) base (base+202#64)
      (decide ((capacity-24#64).toNat < needed.toNat))
    have criterion := guard_capacity_room capacity needed (by omega)
    by_cases small : capacity.toNat < 24 + needed.toNat
    · have test : decide ((capacity-24#64).toNat < needed.toNat) = true := decide_eq_true (criterion.mpr small)
      rw [if_pos test] at pc
      rw [if_pos small]
      exact pc
    · have test : ¬ decide ((capacity-24#64).toNat < needed.toNat) = true :=
        fun holds => small (criterion.mp (of_decide_eq_true holds))
      rw [if_neg test] at pc
      rw [if_neg small]
      exact pc

def capacityTestTrace (base output : Address) (capacity : Nat) : List PublicAccess :=
  [dataReadEvent base 186 output 8] ++ pcEvents base [190,192] ++
    if capacity < 24 then [] else pcEvents base [196,198]

theorem capacity_test_observed {p : Placement} {s : Machine} {base output capacity needed : Address}
    (h : CapacityGrant p s base output capacity) (decoded : GPR.x5.get s = some needed) :
    ObservedSteps base s (capacityTestTrace base output capacity.toNat) (capacityFinal s base capacity needed) := by
  have header := capacity_header_observed h
  unfold capacityTestTrace
  by_cases short : capacity.toNat < 24
  · simp only [capacityFinal,if_pos short,List.append_nil]
    exact header
  · rw [if_neg short]
    exact header.append (capacity_payload_observed h (by omega) decoded)

end Discv5.ENRTextDecode.RISCV64
