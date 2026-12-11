import Proofs.Discv5NodeAddRISCV64RootPeer
import Proofs.Discv5NodeAddRISCV64Count
import Proofs.Discv5NodeAddRISCV64SavedPresence

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.SetEndpoint.RISCV64 (branchTaken)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

theorem members_select {p : Placement} {s t : Machine} {base count free : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (sp : t.regs.get? .x2 = some (localStack s).base)
    (pc : t.regs.get? .PC = some (base + 158#64))
    (input10 : t.regs.get? .x10 = some count)
    (input11 : t.regs.get? .x11 = some free) :
    ∃ u trace, Replay base (continuation s) t trace u ∧ trace.length = 3 ∧ Frame p s u ∧
      u.regs.get? .PC = some (if 16 ≤ count.toNat then base + 170#64 else base + 166#64) ∧ u.mem = t.mem ∧
      u.regs.get? .x19 = some free ∧ (SavedPresence t → SavedPresence u) ∧
      (∀ r, r = .x2 ∨ r = .x9 ∨ r = .x18 ∨ r = .x20 ∨ r = .x21 ∨ r = .x26 →
        u.regs.get? r = t.regs.get? r) ∧
      (SafeReplay p s base t trace u ∧ PeerReplay p s base t trace u) ∧ trace = [quietEvent base ⟨60,by decide⟩, quietEvent base ⟨61,by decide⟩, quietEvent base ⟨62,by decide⟩] := by
  let i0 : SiteIndex := ⟨60, by decide⟩
  let i1 : SiteIndex := ⟨61, by decide⟩
  let i2 : SiteIndex := ⟨62, by decide⟩
  let a0 := registerStep base i0 t (.Regidx 19) free
  have f0 : Frame p s a0 := register_frame frame _ _ (by decide)
  have pc1 : a0.regs.get? .PC = some (sitePC base i1) :=
    (register_pc _ _ _ _ _).trans (congrArg some (following base _ _ (by decide)))
  have step0 := move_register entry frame i0 pc (.Regidx 11) (.Regidx 19) free rfl input11
  let a1 := registerStep base i1 a0 (.Regidx 17) 16
  have f1 : Frame p s a1 := register_frame f0 _ _ (by decide)
  have pc2 : a1.regs.get? .PC = some (sitePC base i2) :=
    (register_pc _ _ _ _ _).trans (congrArg some (following base _ _ (by decide)))
  have step1 := add_register_immediate entry f0 i1 pc1 (.Regidx 0) (.Regidx 17) 16 0 rfl rfl
  change NativeStep base a0 _ (registerStep base i1 a0 (.Regidx 17) (0#64 + 16#64)) at step1
  rw [BitVec.zero_add] at step1
  let destination : SiteIndex := ⟨65, by decide⟩
  let selectedPC : Address := if 16 ≤ count.toNat then base + 170#64 else base + 166#64
  let u := branchState a1 selectedPC
  have targetPC : sitePC base i2 + (8 : BitVec 13).signExtend 64 = sitePC base destination := by
    unfold sitePC
    rw [BitVec.add_assoc]
    rfl
  have left : a1.regs.get? .x10 = some count := by
    unfold a1
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    unfold a0
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact input10
  have right : a1.regs.get? .x17 = some 16 := by
    unfold a1
    change (put (put (put a0 .nextPC _) .x17 _) .PC _).regs.get? .x17 = _
    rw [read_put_other _ _ _ _ (by decide),read_put]
  have branch := branch_register entry f1 i2 pc2 (.Regidx 10) (.Regidx 17) 8 .BGEU rfl
    count 16 left right (targetPC.symm ▸ site_aligned entry destination)
  change NativeStep base a1 _ (branchState a1 (if branchTaken .BGEU count 16 then
    sitePC base i2 + (8 : BitVec 13).signExtend 64 else fallPC base i2)) at branch
  rw [targetPC] at branch
  have selected : (if branchTaken .BGEU count 16 then sitePC base destination else fallPC base i2) = selectedPC := by
    have comparison : branchTaken .BGEU count 16 = decide (16 ≤ count.toNat) := by
      simp [branchTaken, zopz0zKzJ_u, Sail.BitVec.toNatInt] <;> omega
    rw [comparison, following base i2 (⟨63, by decide⟩ : SiteIndex) (by decide)]
    by_cases holds : 16 ≤ count.toNat <;> simp [selectedPC, holds] <;> rfl
  rw [selected] at branch
  have spA : a0.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans sp
  have spB : a1.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans spA
  have spU : u.regs.get? .x2 = some (localStack s).base := by
    unfold u branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    exact spB
  have safe := SafeReplay.callerLocal entry i0 frame sp pc rfl rfl step0
      (SafeReplay.callerLocal entry i1 f0 spA pc1 rfl rfl step1
      (SafeReplay.callerLocal entry i2 f1 spB pc2 rfl rfl branch
      (.done ⟨stack_at_depth entry (n := 144) (by decide) spU,branch_frame f1 _⟩)))
  have peer := PeerReplay.callerLocal entry i0 frame pc rfl rfl step0
      (PeerReplay.callerLocal entry i1 f0 pc1 rfl rfl step1
      (PeerReplay.callerLocal entry i2 f1 pc2 rfl rfl branch
      (.done _)))
  refine ⟨u, _, .next (caller_running entry i0 pc) step0 (.next (caller_running entry i1 pc1) step1 (.next (caller_running entry i2 pc2) branch (.done _))),
    rfl,branch_frame f1 _, read_put _ _ _, ?_, ?_, ?_, ?_,⟨safe,peer⟩,rfl⟩
  · change a1.mem = t.mem
    exact (register_memory _ _ _ _ _).trans (register_memory _ _ _ _ _)
  · unfold u branchState
    rw [read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide)]
    unfold a1
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    unfold a0
    change (put (put (put t .nextPC _) .x19 _) .PC _).regs.get? .x19 = _
    rw [read_put_other _ _ _ _ (by decide),read_put]
  · intro present
    exact ((present.step _ _ _ _).step _ _ _ _).branch _
  · intro r fixed
    rcases fixed with rfl | rfl | rfl | rfl | rfl | rfl <;>
      unfold u branchState a1 a0 <;>
      rw [read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide),
        register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
        register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem replacement_select {p : Placement} {s t : Machine} {base count free oldest : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (sp : t.regs.get? .x2 = some (localStack s).base)
    (pc : t.regs.get? .PC = some (base + 180#64))
    (input10 : t.regs.get? .x10 = some count)
    (input11 : t.regs.get? .x11 = some free)
    (input12 : t.regs.get? .x12 = some oldest) :
    ∃ u trace, Replay base (continuation s) t trace u ∧ trace.length = 3 ∧ Frame p s u ∧
      u.regs.get? .PC = some (if count.toNat < 10 then base + 190#64 else base + 188#64) ∧ u.mem = t.mem ∧
      u.regs.get? .x19 = some free ∧
      u.regs.get? .x12 = some oldest ∧
      (SavedPresence t → SavedPresence u) ∧
      (∀ r, r = .x2 ∨ r = .x9 ∨ r = .x18 ∨ r = .x20 ∨ r = .x21 ∨ r = .x26 →
        u.regs.get? r = t.regs.get? r) ∧
      (SafeReplay p s base t trace u ∧ PeerReplay p s base t trace u) ∧ trace = [quietEvent base ⟨69,by decide⟩, quietEvent base ⟨70,by decide⟩, quietEvent base ⟨71,by decide⟩] := by
  let i0 : SiteIndex := ⟨69, by decide⟩
  let i1 : SiteIndex := ⟨70, by decide⟩
  let i2 : SiteIndex := ⟨71, by decide⟩
  let a0 := registerStep base i0 t (.Regidx 19) free
  have f0 : Frame p s a0 := register_frame frame _ _ (by decide)
  have pc1 : a0.regs.get? .PC = some (sitePC base i1) :=
    (register_pc _ _ _ _ _).trans (congrArg some (following base _ _ (by decide)))
  have step0 := move_register entry frame i0 pc (.Regidx 11) (.Regidx 19) free rfl input11
  let a1 := registerStep base i1 a0 (.Regidx 17) 10
  have f1 : Frame p s a1 := register_frame f0 _ _ (by decide)
  have pc2 : a1.regs.get? .PC = some (sitePC base i2) :=
    (register_pc _ _ _ _ _).trans (congrArg some (following base _ _ (by decide)))
  have step1 := add_register_immediate entry f0 i1 pc1 (.Regidx 0) (.Regidx 17) 10 0 rfl rfl
  change NativeStep base a0 _ (registerStep base i1 a0 (.Regidx 17) (0#64 + 10#64)) at step1
  rw [BitVec.zero_add] at step1
  let destination : SiteIndex := ⟨73, by decide⟩
  let selectedPC : Address := if count.toNat < 10 then base + 190#64 else base + 188#64
  let u := branchState a1 selectedPC
  have targetPC : sitePC base i2 + (6 : BitVec 13).signExtend 64 = sitePC base destination := by
    unfold sitePC
    rw [BitVec.add_assoc]
    rfl
  have left : a1.regs.get? .x10 = some count := by
    unfold a1
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    unfold a0
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact input10
  have right : a1.regs.get? .x17 = some 10 := by
    unfold a1
    change (put (put (put a0 .nextPC _) .x17 _) .PC _).regs.get? .x17 = _
    rw [read_put_other _ _ _ _ (by decide),read_put]
  have branch := branch_register entry f1 i2 pc2 (.Regidx 10) (.Regidx 17) 6 .BLTU rfl
    count 10 left right (targetPC.symm ▸ site_aligned entry destination)
  change NativeStep base a1 _ (branchState a1 (if branchTaken .BLTU count 10 then
    sitePC base i2 + (6 : BitVec 13).signExtend 64 else fallPC base i2)) at branch
  rw [targetPC] at branch
  have selected : (if branchTaken .BLTU count 10 then sitePC base destination else fallPC base i2) = selectedPC := by
    have comparison : branchTaken .BLTU count 10 = decide (count.toNat < 10) := by
      simp [branchTaken, zopz0zI_u, Sail.BitVec.toNatInt] <;> omega
    rw [comparison, following base i2 (⟨72, by decide⟩ : SiteIndex) (by decide)]
    by_cases holds : count.toNat < 10 <;> simp [selectedPC, holds] <;> rfl
  rw [selected] at branch
  have spA : a0.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans sp
  have spB : a1.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans spA
  have spU : u.regs.get? .x2 = some (localStack s).base := by
    unfold u branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    exact spB
  have safe := SafeReplay.callerLocal entry i0 frame sp pc rfl rfl step0
      (SafeReplay.callerLocal entry i1 f0 spA pc1 rfl rfl step1
      (SafeReplay.callerLocal entry i2 f1 spB pc2 rfl rfl branch
      (.done ⟨stack_at_depth entry (n := 144) (by decide) spU,branch_frame f1 _⟩)))
  have peer := PeerReplay.callerLocal entry i0 frame pc rfl rfl step0
      (PeerReplay.callerLocal entry i1 f0 pc1 rfl rfl step1
      (PeerReplay.callerLocal entry i2 f1 pc2 rfl rfl branch
      (.done _)))
  refine ⟨u, _, .next (caller_running entry i0 pc) step0 (.next (caller_running entry i1 pc1) step1 (.next (caller_running entry i2 pc2) branch (.done _))),
    rfl,branch_frame f1 _, read_put _ _ _, ?_, ?_, ?_, ?_,?_,⟨safe,peer⟩,rfl⟩
  · change a1.mem = t.mem
    exact (register_memory _ _ _ _ _).trans (register_memory _ _ _ _ _)
  · unfold u branchState
    rw [read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide)]
    unfold a1
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    unfold a0
    change (put (put (put t .nextPC _) .x19 _) .PC _).regs.get? .x19 = _
    rw [read_put_other _ _ _ _ (by decide),read_put]
  · unfold u branchState
    rw [read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide)]
    unfold a1
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    unfold a0
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact input12
  · intro present
    exact ((present.step _ _ _ _).step _ _ _ _).branch _
  · intro r fixed
    rcases fixed with rfl | rfl | rfl | rfl | rfl | rfl <;>
      unfold u branchState a1 a0 <;>
      rw [read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide),
        register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
        register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem omit_or_clear {p : Placement} {s t : Machine} {base selected marker : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (sp : t.regs.get? .x2 = some (localStack s).base)
    (pc : t.regs.get? .PC = some (base + 192#64))
    (input19 : t.regs.get? .x19 = some selected)
    (input21 : t.regs.get? .x21 = some marker) :
    ∃ u trace, Replay base (continuation s) t trace u ∧ trace.length = 2 ∧ Frame p s u ∧
      u.regs.get? .PC = some (if selected = 0#64 then base + 324#64 else base + 198#64) ∧ u.mem = t.mem ∧
      u.regs.get? .x10 = some 0 ∧
      u.regs.get? .x19 = some selected ∧
      u.regs.get? .x21 = some marker ∧
      (SavedPresence t → SavedPresence u) ∧
      (∀ r, r = .x2 ∨ r = .x9 ∨ r = .x18 ∨ r = .x20 ∨ r = .x21 ∨ r = .x26 →
        u.regs.get? r = t.regs.get? r) ∧
      (SafeReplay p s base t trace u ∧ PeerReplay p s base t trace u) ∧ trace = [quietEvent base ⟨74,by decide⟩, quietEvent base ⟨75,by decide⟩] := by
  let i0 : SiteIndex := ⟨74, by decide⟩
  let i1 : SiteIndex := ⟨75, by decide⟩
  let a0 := registerStep base i0 t (.Regidx 10) 0
  have f0 : Frame p s a0 := register_frame frame _ _ (by decide)
  have pc1 : a0.regs.get? .PC = some (sitePC base i1) :=
    (register_pc _ _ _ _ _).trans (congrArg some (following base _ _ (by decide)))
  have step0 := add_register_immediate entry frame i0 pc (.Regidx 0) (.Regidx 10) 0 0 rfl rfl
  change NativeStep base t _ (registerStep base i0 t (.Regidx 10) (0#64 + 0#64)) at step0
  rw [BitVec.zero_add] at step0
  let destination : SiteIndex := ⟨110, by decide⟩
  let selectedPC : Address := if selected = 0#64 then base + 324#64 else base + 198#64
  let u := branchState a0 selectedPC
  have targetPC : sitePC base i1 + (130 : BitVec 13).signExtend 64 = sitePC base destination := by
    unfold sitePC
    rw [BitVec.add_assoc]
    rfl
  have left : a0.regs.get? .x19 = some selected := by
    unfold a0
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact input19
  have right : Discv5.SetEndpoint.RISCV64.decodeGPR a0 (.Regidx 0) = some 0 := rfl
  have branch := branch_register entry f0 i1 pc1 (.Regidx 19) (.Regidx 0) 130 .BEQ rfl
    selected 0 left right (targetPC.symm ▸ site_aligned entry destination)
  change NativeStep base a0 _ (branchState a0 (if branchTaken .BEQ selected 0 then
    sitePC base i1 + (130 : BitVec 13).signExtend 64 else fallPC base i1)) at branch
  rw [targetPC] at branch
  have selected : (if branchTaken .BEQ selected 0 then sitePC base destination else fallPC base i1) = selectedPC := by
    have comparison : branchTaken .BEQ selected 0 = decide (selected = 0#64) := by
      rfl
    rw [comparison, following base i1 (⟨76, by decide⟩ : SiteIndex) (by decide)]
    by_cases holds : selected = 0#64 <;> simp [selectedPC, holds] <;> rfl
  rw [selected] at branch
  have spA : a0.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans sp
  have spU : u.regs.get? .x2 = some (localStack s).base := by
    unfold u branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    exact spA
  have safe := SafeReplay.callerLocal entry i0 frame sp pc rfl rfl step0
      (SafeReplay.callerLocal entry i1 f0 spA pc1 rfl rfl branch
      (.done ⟨stack_at_depth entry (n := 144) (by decide) spU,branch_frame f0 _⟩))
  have peer := PeerReplay.callerLocal entry i0 frame pc rfl rfl step0
      (PeerReplay.callerLocal entry i1 f0 pc1 rfl rfl branch
      (.done _))
  refine ⟨u, _, .next (caller_running entry i0 pc) step0 (.next (caller_running entry i1 pc1) branch (.done _)),
    rfl,branch_frame f0 _, read_put _ _ _, ?_, ?_, ?_, ?_, ?_,?_,⟨safe,peer⟩,rfl⟩
  · change a0.mem = t.mem
    exact (register_memory _ _ _ _ _)
  · unfold u branchState
    rw [read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide)]
    unfold a0
    change (put (put (put t .nextPC _) .x10 _) .PC _).regs.get? .x10 = _
    rw [read_put_other _ _ _ _ (by decide),read_put]
  · unfold u branchState
    rw [read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide)]
    unfold a0
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact input19
  · unfold u branchState
    rw [read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide)]
    unfold a0
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact input21
  · intro present
    exact (present.step _ _ _ _).branch _
  · intro r fixed
    rcases fixed with rfl | rfl | rfl | rfl | rfl | rfl <;>
      unfold u branchState a0 <;>
      rw [read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide),
        register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]


theorem select_member_slot {p : Placement} {s t : Machine} {base selected : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (sp : t.regs.get? .x2 = some (localStack s).base)
    (pc : t.regs.get? .PC = some (base + 166#64))
    (slot : t.regs.get? .x19 = some selected) :
    ∃ u trace, Replay base (continuation s) t trace u ∧ trace.length = 2 ∧ Frame p s u ∧
      u.regs.get? .PC = some (base + 192#64) ∧ u.mem = t.mem ∧
      u.regs.get? .x19 = some selected ∧ u.regs.get? .x21 = some 1 ∧
      (SavedPresence t → SavedPresence u) ∧
      (∀ r, r = .x2 ∨ r = .x9 ∨ r = .x18 ∨ r = .x20 ∨ r = .x26 →
        u.regs.get? r = t.regs.get? r) ∧
      (SafeReplay p s base t trace u ∧ PeerReplay p s base t trace u) ∧ trace = [quietEvent base ⟨63,by decide⟩, quietEvent base ⟨64,by decide⟩] := by
  let assign : SiteIndex := ⟨63, by decide⟩
  let jump : SiteIndex := ⟨64, by decide⟩
  let target : SiteIndex := ⟨74, by decide⟩
  let a := registerStep base assign t (.Regidx 21) 1
  let u := branchState a (sitePC base target)
  have fa : Frame p s a := register_frame frame _ _ (by decide)
  have first := add_register_immediate entry frame assign pc (.Regidx 0) (.Regidx 21) 1 0 rfl rfl
  change NativeStep base t _ (registerStep base assign t (.Regidx 21) (0#64 + 1#64)) at first
  rw [BitVec.zero_add] at first
  have pcA : a.regs.get? .PC = some (sitePC base jump) :=
    (register_pc _ _ _ _ _).trans (congrArg some (following base assign jump (by decide)))
  have linked : sitePC base jump + (24 : BitVec 21).signExtend 64 = sitePC base target := by
    unfold sitePC
    rw [BitVec.add_assoc]
    rfl
  have second := jump_register_zero entry fa jump pcA 24 rfl (linked.symm ▸ site_aligned entry target)
  rw [linked] at second
  have spA : a.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans sp
  have spU : u.regs.get? .x2 = some (localStack s).base := by
    unfold u branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    exact spA
  have safe := SafeReplay.callerLocal entry assign frame sp pc rfl rfl first
      (SafeReplay.callerLocal entry jump fa spA pcA rfl rfl second
      (.done ⟨stack_at_depth entry (n := 144) (by decide) spU,branch_frame fa _⟩))
  have peer := PeerReplay.callerLocal entry assign frame pc rfl rfl first
      (PeerReplay.callerLocal entry jump fa pcA rfl rfl second
      (.done _))
  refine ⟨u,_,.next (caller_running entry assign pc) first
    (.next (caller_running entry jump pcA) second (.done _)),rfl,branch_frame fa _,read_put _ _ _,
    register_memory _ _ _ _ _,?_,?_,?_,?_,⟨safe,peer⟩,rfl⟩
  · unfold u branchState a
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact slot
  · unfold u branchState a
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    change (put (put (put t .nextPC _) .x21 _) .PC _).regs.get? .x21 = _
    rw [read_put_other _ _ _ _ (by decide),read_put]
  · intro present
    exact (present.step _ _ _ _).branch _
  · intro r fixed
    rcases fixed with rfl | rfl | rfl | rfl | rfl <;>
      unfold u branchState a <;>
      rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
        register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem select_replacement_slot {p : Placement} {s t : Machine} {base free oldest : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (chooseFree : Bool)
    (sp : t.regs.get? .x2 = some (localStack s).base)
    (pc : t.regs.get? .PC = some (if chooseFree then base + 190#64 else base + 188#64))
    (freeSlot : t.regs.get? .x19 = some free)
    (oldestSlot : t.regs.get? .x12 = some oldest) :
    ∃ u trace, Replay base (continuation s) t trace u ∧ trace.length ≤ 2 ∧ Frame p s u ∧
      u.regs.get? .PC = some (base + 192#64) ∧ u.mem = t.mem ∧
      u.regs.get? .x19 = some (if chooseFree then free else oldest) ∧ u.regs.get? .x21 = some 2 ∧
      (SavedPresence t → SavedPresence u) ∧
      (∀ r, r = .x2 ∨ r = .x9 ∨ r = .x18 ∨ r = .x20 ∨ r = .x26 →
        u.regs.get? r = t.regs.get? r) ∧
      (SafeReplay p s base t trace u ∧ PeerReplay p s base t trace u) ∧ trace = (if chooseFree then [] else [quietEvent base ⟨72,by decide⟩]) ++ [quietEvent base ⟨73,by decide⟩] := by
  let setOldest : SiteIndex := ⟨72, by decide⟩
  let setKind : SiteIndex := ⟨73, by decide⟩
  let clearResult : SiteIndex := ⟨74, by decide⟩
  let a := if chooseFree then t else registerStep base setOldest t (.Regidx 19) oldest
  let u := registerStep base setKind a (.Regidx 21) 2
  have pre : ∃ trace, Replay base (continuation s) t trace a ∧ trace.length ≤ 1 ∧ Frame p s a ∧
      a.regs.get? .PC = some (sitePC base setKind) ∧ a.mem = t.mem ∧
      a.regs.get? .x19 = some (if chooseFree then free else oldest) ∧
      (∀ r, r = .x2 ∨ r = .x9 ∨ r = .x18 ∨ r = .x20 ∨ r = .x26 →
        a.regs.get? r = t.regs.get? r) ∧
      (SafeReplay p s base t trace a ∧ PeerReplay p s base t trace a) ∧ trace = (if chooseFree then [] else [quietEvent base setOldest]) := by
    cases chooseFree
    · have old := move_register entry frame setOldest pc (.Regidx 12) (.Regidx 19) oldest rfl oldestSlot
      refine ⟨_,.next (caller_running entry setOldest pc) old (.done _),Nat.le_refl _,
        register_frame frame _ _ (by decide),?_,register_memory _ _ _ _ _,?_,?_,?_,rfl⟩
      · exact (register_pc _ _ _ _ _).trans (congrArg some (following base setOldest setKind (by decide)))
      · change (put (put (put t .nextPC _) .x19 _) .PC _).regs.get? .x19 = _
        rw [read_put_other _ _ _ _ (by decide),read_put]
        rfl
      · intro r fixed
        rcases fixed with rfl | rfl | rfl | rfl | rfl <;>
          exact register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)
      · have fa : Frame p s a := register_frame frame _ _ (by decide)
        have spA : a.regs.get? .x2 = some (localStack s).base :=
          (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans sp
        exact ⟨SafeReplay.callerLocal entry setOldest frame sp pc rfl rfl old
          (.done ⟨stack_at_depth entry (n := 144) (by decide) spA,fa⟩),
          PeerReplay.callerLocal entry setOldest frame pc rfl rfl old (.done _)⟩
    · exact ⟨[],.done _,by decide,frame,pc,rfl,freeSlot,(fun _ _ => rfl),
        ⟨.done ⟨stack_at_depth entry (n := 144) (by decide) sp,frame⟩,.done _⟩,rfl⟩
  obtain ⟨headTrace,replay,hLen,fa,loc,mem,slot,kept,⟨headSafe,headPeer⟩,headExact⟩ := pre
  have marker := add_register_immediate entry fa setKind loc (.Regidx 0) (.Regidx 21) 2 0 rfl rfl
  change NativeStep base a _ (registerStep base setKind a (.Regidx 21) (0#64 + 2#64)) at marker
  rw [BitVec.zero_add] at marker
  have spA := (kept .x2 (by simp)).trans sp
  have spU : u.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans spA
  have tailSafe := SafeReplay.callerLocal entry setKind fa spA loc rfl rfl marker
    (.done ⟨stack_at_depth entry (n := 144) (by decide) spU,register_frame fa _ _ (by decide)⟩)
  have tailPeer := PeerReplay.callerLocal entry setKind fa loc rfl rfl marker (.done _)
  refine ⟨u,headTrace ++ _,replay.append (.next (caller_running entry setKind loc) marker (.done _)),by simp only [List.length_append,List.length_singleton]; omega,
    register_frame fa _ _ (by decide),?_,(register_memory _ _ _ _ _).trans mem,?_,?_,?_,?_,⟨headSafe.append tailSafe,headPeer.append tailPeer⟩,?_⟩
  · exact (register_pc _ _ _ _ _).trans (congrArg some (following base setKind clearResult (by decide)))
  · exact (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans slot
  · change (put (put (put a .nextPC _) .x21 _) .PC _).regs.get? .x21 = _
    rw [read_put_other _ _ _ _ (by decide),read_put]
  · intro present
    have atSet : SavedPresence a := by
      cases chooseFree
      · exact present.step _ _ _ _
      · exact present
    exact atSet.step _ _ _ _
  · intro r fixed
    have original := kept r fixed
    exact Eq.trans (by
      rcases fixed with rfl | rfl | rfl | rfl | rfl <;>
        exact register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)) original
  · rw [headExact]
    rfl

end Discv5.NodeAdd.RISCV64
