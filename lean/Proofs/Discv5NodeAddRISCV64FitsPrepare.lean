import Proofs.Discv5NodeAddRISCV64CountSelect
import Proofs.Discv5NodeAddRISCV64SavedPresence

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

private def knownFitsHeadTrace (base : Address) : List Discv5.Bucket.RISCV64.Access :=
  [quietEvent base ⟨37,by decide⟩, quietEvent base ⟨38,by decide⟩]

private def knownFitsTailTrace (base slot : Address) : List Discv5.Bucket.RISCV64.Access :=
  let loadSite : SiteIndex := ⟨39,by decide⟩
  [Discv5.Bucket.RISCV64.observe (sitePC base loadSite) (siteAt loadSite) (slot + 105#64),
    quietEvent base ⟨40,by decide⟩, quietEvent base ⟨41,by decide⟩]

def knownFitsPrepareTrace (base slot : Address) : List Discv5.Bucket.RISCV64.Access :=
  knownFitsHeadTrace base ++ knownFitsTailTrace base slot

private def newFitsHeadTrace (base : Address) : List Discv5.Bucket.RISCV64.Access :=
  [quietEvent base ⟨49,by decide⟩, quietEvent base ⟨50,by decide⟩, quietEvent base ⟨51,by decide⟩]

private def newFitsTailTrace (base : Address) : List Discv5.Bucket.RISCV64.Access :=
  [quietEvent base ⟨52,by decide⟩, quietEvent base ⟨53,by decide⟩, quietEvent base ⟨54,by decide⟩]

def newFitsPrepareTrace (base : Address) : List Discv5.Bucket.RISCV64.Access :=
  newFitsHeadTrace base ++ newFitsTailTrace base

theorem existing_fits_head {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t) (present : SavedPresence t)
    (pc : t.regs.get? .PC = some (base + 98#64))
    (input2 : t.regs.get? .x2 = some ((localStack s).base))
    (input26 : t.regs.get? .x26 = some (scratchBase s)) :
    ∃ u trace, Replay base (continuation s) t trace u ∧ trace.length = 2 ∧ Frame p s u ∧ SavedPresence u ∧
      u.regs.get? .PC = some (base + 102#64) ∧ u.mem = t.mem ∧
      u.regs.get? .x10 = some (scratchBase s) ∧
      u.regs.get? .x11 = some ((endpointBuffer s).base) ∧
      (∀ r, r = .x2 ∨ r = .x9 ∨ r = .x18 ∨ r = .x19 ∨ r = .x20 ∨ r = .x26 → u.regs.get? r = t.regs.get? r) ∧
      (SafeReplay p s base t trace u ∧ PeerReplay p s base t trace u) ∧ trace = knownFitsHeadTrace base := by
  let i0 : SiteIndex := ⟨37, by decide⟩
  let i1 : SiteIndex := ⟨38, by decide⟩
  let i2 : SiteIndex := ⟨39, by decide⟩
  let a0 := registerStep base i0 t (.Regidx 10) (scratchBase s)
  have f0 : Frame p s a0 := register_frame frame _ _ (by decide)
  have pc1 : a0.regs.get? .PC = some (sitePC base i1) :=
    (register_pc _ _ _ _ _).trans (congrArg some (following base _ _ (by decide)))
  have step0 := move_register entry frame i0 pc (.Regidx 26) (.Regidx 10) (scratchBase s) rfl input26
  let a1 := registerStep base i1 a0 (.Regidx 11) ((endpointBuffer s).base)
  have f1 : Frame p s a1 := register_frame f0 _ _ (by decide)
  have pc2 : a1.regs.get? .PC = some (sitePC base i2) :=
    (register_pc _ _ _ _ _).trans (congrArg some (following base _ _ (by decide)))
  have source1 : a0.regs.get? .x2 = some ((localStack s).base) := by
    unfold a0
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact input2
  have step1 := add_register_immediate entry f0 i1 pc1 (.Regidx 2) (.Regidx 11) 112 (localStack s).base rfl source1
  have sp0 : a0.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans input2
  have sp1 : a1.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans sp0
  have safe := SafeReplay.callerLocal entry i0 frame input2 pc rfl rfl step0
      (SafeReplay.callerLocal entry i1 f0 sp0 pc1 rfl rfl step1
      (.done ⟨stack_at_depth entry (n := 144) (by decide) sp1,f1⟩))
  have peer := PeerReplay.callerLocal entry i0 frame pc rfl rfl step0
      (PeerReplay.callerLocal entry i1 f0 pc1 rfl rfl step1
      (.done _))
  refine ⟨a1,_,.next (caller_running entry i0 pc) step0 (
    .next (caller_running entry i1 pc1) step1 (
    .done _)),rfl,f1,((present.step _ _ _ _).step _ _ _ _),pc2,(register_memory base i1 a0 _ _).trans (register_memory base i0 t _ _),?_, ?_, ?_,⟨safe,peer⟩,rfl⟩
  · unfold a1
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    unfold a0
    change (put (put (put t .nextPC _) .x10 _) .PC _).regs.get? .x10 = _
    rw [read_put_other _ _ _ _ (by decide),read_put]
  · unfold a1
    change (put (put (put a0 .nextPC _) .x11 _) .PC _).regs.get? .x11 = _
    rw [read_put_other _ _ _ _ (by decide),read_put]
  · intro r fixed
    rcases fixed with rfl | rfl | rfl | rfl | rfl | rfl <;>
      unfold a1 a0 <;>
      rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
        register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]

private theorem fits_call {p : Placement} {s t : Machine} {base : Address} {i : SiteIndex} {offset : Nat}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (pc : t.regs.get? .PC = some (sitePC base i)) (atOffset : (siteAt i).offset = offset)
    (known : childAtOffset offset = some .fits) :
    let u := entered base .fits offset t
    NativeStep base t (observed t (sitePC base i) (siteAt i)) u ∧ Frame p s u ∧
      u.regs.get? .PC = some (childPC base .fits) ∧
      u.regs.get? .x1 = some (resumePC base offset) ∧ u.mem = t.mem := by
  have linked : childAtOffset (siteAt i).offset = some .fits := atOffset ▸ known
  obtain ⟨imm,op,width,edge⟩ := linked_call linked
  have run := invoke entry frame i pc .fits imm op width edge
  rw [atOffset] at run
  exact run

theorem existing_fits_tail {p : Placement} {s t : Machine} {base : Address} {excluded : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t) (present : SavedPresence t)
    (input2 : t.regs.get? .x2 = some (localStack s).base)
    (pc : t.regs.get? .PC = some (base + 102#64))
    (input19 : t.regs.get? .x19 = some (excluded)) (allowed : SpanOf (Readable p s) (excluded + 105#64) 1) :
    let bucket : Address := ((view p t).byteAt (excluded + 105#64)).zeroExtend 64
    ∃ u trace, Replay base (continuation s) t trace u ∧ trace.length = 3 ∧ Frame p s u ∧ SavedPresence u ∧
      u.regs.get? .PC = some (childPC base .fits) ∧ u.mem = t.mem ∧
      u.regs.get? .x1 = some (resumePC base 108) ∧
      u.regs.get? .x12 = some (bucket) ∧
      u.regs.get? .x13 = some (excluded) ∧
      (∀ r, r = .x2 ∨ r = .x9 ∨ r = .x10 ∨ r = .x11 ∨ r = .x18 ∨ r = .x19 ∨ r = .x20 ∨ r = .x26 → u.regs.get? r = t.regs.get? r) ∧
      (SafeReplay p s base t trace u ∧ PeerReplay p s base t trace u) ∧ trace = knownFitsTailTrace base excluded := by
  let bucket : Address := ((view p t).byteAt (excluded + 105#64)).zeroExtend 64
  let i0 : SiteIndex := ⟨39, by decide⟩
  let i1 : SiteIndex := ⟨40, by decide⟩
  let i2 : SiteIndex := ⟨41, by decide⟩
  let a0 := registerStep base i0 t (.Regidx 12) (bucket)
  have f0 : Frame p s a0 := register_frame frame _ _ (by decide)
  have pc1 : a0.regs.get? .PC = some (sitePC base i1) :=
    (register_pc _ _ _ _ _).trans (congrArg some (following base _ _ (by decide)))
  have step0 := load_unsigned_byte entry frame i0 pc (.Regidx 19) (.Regidx 12) 105 excluded rfl input19 allowed
  let a1 := registerStep base i1 a0 (.Regidx 13) (excluded)
  have f1 : Frame p s a1 := register_frame f0 _ _ (by decide)
  have pc2 : a1.regs.get? .PC = some (sitePC base i2) :=
    (register_pc _ _ _ _ _).trans (congrArg some (following base _ _ (by decide)))
  have source1 : a0.regs.get? .x19 = some (excluded) := by
    unfold a0
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact input19
  have step1 := move_register entry f0 i1 pc1 (.Regidx 19) (.Regidx 13) (excluded) rfl source1
  let u := entered base .fits 108 a1
  obtain ⟨call,post,loc,link,noWrite⟩ := fits_call (i := i2) (offset := 108) entry f1 pc2 rfl rfl
  have sp0 : a0.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans input2
  have sp1 : a1.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans sp0
  have spU : u.regs.get? .x2 = some (localStack s).base := by
    unfold u entered
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    exact sp1
  have readAddress : (observed t (sitePC base i0) (siteAt i0)).read = some (excluded + 105#64,1) := by
    change some ((t.regs.get? .x19).getD 0 + 105#64,1) = _
    rw [input19]; rfl
  have grant := granted_caller (t := t) entry i0
    (fun a w same => by
      rw [readAddress] at same
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj same)
      exact allowed)
    (fun _ _ bad => by cases bad)
  have aligned : WordEventAligned (observed t (sitePC base i0) (siteAt i0)) := by
    exact ⟨by simp [readAddress],by intro a bad; cases bad⟩
  have safe := SafeReplay.next ⟨stack_at_depth entry (n := 144) (by decide) input2,frame⟩ grant (caller_running entry i0 pc) step0
      (SafeReplay.callerLocal entry i1 f0 sp0 pc1 rfl rfl step1
      (SafeReplay.callerLocal entry i2 f1 sp1 pc2 rfl rfl call
      (.done ⟨stack_at_depth entry (n := 144) (by decide) spU,post⟩)))
  have peer := PeerReplay.next step0 (root_peer_step entry frame i0 pc grant aligned step0)
      (PeerReplay.callerLocal entry i1 f0 pc1 rfl rfl step1
      (PeerReplay.callerLocal entry i2 f1 pc2 rfl rfl call
      (.done _)))
  refine ⟨u,_,.next (caller_running entry i0 pc) step0 (
    .next (caller_running entry i1 pc1) step1 (
    .next (caller_running entry i2 pc2) call (.done _))),
    rfl,post,((present.step _ _ _ _).step _ _ _ _).enter _ .fits 108,loc,noWrite.trans ((register_memory base i1 a0 _ _).trans (register_memory base i0 t _ _)),link,?_, ?_, ?_,⟨safe,peer⟩,?_⟩
  · unfold u entered
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    unfold a1
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    unfold a0
    change (put (put (put t .nextPC _) .x12 _) .PC _).regs.get? .x12 = _
    rw [read_put_other _ _ _ _ (by decide),read_put]
  · unfold u entered
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    unfold a1
    change (put (put (put a0 .nextPC _) .x13 _) .PC _).regs.get? .x13 = _
    rw [read_put_other _ _ _ _ (by decide),read_put]
  · intro r fixed
    rcases fixed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      unfold u entered a1 a0 <;>
      rw [read_put_other _ _ _ _ (by decide),
        read_put_other _ _ _ _ (by decide),
        read_put_other _ _ _ _ (by decide),
        register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
        register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]

  · simp only [knownFitsTailTrace, i0, observed, quietEvent]
    have addr : effectiveAddress t (siteAt ⟨39,by decide⟩) = excluded + 105#64 := by
      change (t.regs.get? .x19).getD 0 + 105#64 = _
      rw [input19]; rfl
    rw [addr]
    rfl

theorem fresh_fits_head {p : Placement} {s t : Machine} {base : Address} {bucket : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t) (present : SavedPresence t)
    (pc : t.regs.get? .PC = some (base + 132#64))
    (input2 : t.regs.get? .x2 = some ((localStack s).base))
    (input26 : t.regs.get? .x26 = some (scratchBase s))
    (input10 : t.regs.get? .x10 = some (bucket)) :
    ∃ u trace, Replay base (continuation s) t trace u ∧ trace.length = 3 ∧ Frame p s u ∧ SavedPresence u ∧
      u.regs.get? .PC = some (base + 138#64) ∧ u.mem = t.mem ∧
      u.regs.get? .x10 = some (scratchBase s) ∧
      u.regs.get? .x11 = some ((endpointBuffer s).base) ∧
      u.regs.get? .x20 = some (bucket) ∧
      (∀ r, r = .x2 ∨ r = .x9 ∨ r = .x18 ∨ r = .x19 ∨ r = .x26 → u.regs.get? r = t.regs.get? r) ∧
      (SafeReplay p s base t trace u ∧ PeerReplay p s base t trace u) ∧ trace = newFitsHeadTrace base := by
  let i0 : SiteIndex := ⟨49, by decide⟩
  let i1 : SiteIndex := ⟨50, by decide⟩
  let i2 : SiteIndex := ⟨51, by decide⟩
  let i3 : SiteIndex := ⟨52, by decide⟩
  let a0 := registerStep base i0 t (.Regidx 20) (bucket)
  have f0 : Frame p s a0 := register_frame frame _ _ (by decide)
  have pc1 : a0.regs.get? .PC = some (sitePC base i1) :=
    (register_pc _ _ _ _ _).trans (congrArg some (following base _ _ (by decide)))
  have step0 := move_register entry frame i0 pc (.Regidx 10) (.Regidx 20) (bucket) rfl input10
  let a1 := registerStep base i1 a0 (.Regidx 10) (scratchBase s)
  have f1 : Frame p s a1 := register_frame f0 _ _ (by decide)
  have pc2 : a1.regs.get? .PC = some (sitePC base i2) :=
    (register_pc _ _ _ _ _).trans (congrArg some (following base _ _ (by decide)))
  have source1 : a0.regs.get? .x26 = some (scratchBase s) := by
    unfold a0
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact input26
  have step1 := move_register entry f0 i1 pc1 (.Regidx 26) (.Regidx 10) (scratchBase s) rfl source1
  let a2 := registerStep base i2 a1 (.Regidx 11) ((endpointBuffer s).base)
  have f2 : Frame p s a2 := register_frame f1 _ _ (by decide)
  have pc3 : a2.regs.get? .PC = some (sitePC base i3) :=
    (register_pc _ _ _ _ _).trans (congrArg some (following base _ _ (by decide)))
  have source2 : a1.regs.get? .x2 = some ((localStack s).base) := by
    unfold a1
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    unfold a0
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact input2
  have step2 := add_register_immediate entry f1 i2 pc2 (.Regidx 2) (.Regidx 11) 112 (localStack s).base rfl source2
  have sp0 : a0.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans input2
  have sp1 : a1.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans sp0
  have sp2 : a2.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans sp1
  have safe := SafeReplay.callerLocal entry i0 frame input2 pc rfl rfl step0
      (SafeReplay.callerLocal entry i1 f0 sp0 pc1 rfl rfl step1
      (SafeReplay.callerLocal entry i2 f1 sp1 pc2 rfl rfl step2
      (.done ⟨stack_at_depth entry (n := 144) (by decide) sp2,f2⟩)))
  have peer := PeerReplay.callerLocal entry i0 frame pc rfl rfl step0
      (PeerReplay.callerLocal entry i1 f0 pc1 rfl rfl step1
      (PeerReplay.callerLocal entry i2 f1 pc2 rfl rfl step2
      (.done _)))
  refine ⟨a2,_,.next (caller_running entry i0 pc) step0 (
    .next (caller_running entry i1 pc1) step1 (
    .next (caller_running entry i2 pc2) step2 (
    .done _))),rfl,f2,(((present.step _ _ _ _).step _ _ _ _).step _ _ _ _),pc3,(register_memory base i2 a1 _ _).trans ((register_memory base i1 a0 _ _).trans (register_memory base i0 t _ _)),?_, ?_, ?_, ?_,⟨safe,peer⟩,rfl⟩
  · unfold a2
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    unfold a1
    change (put (put (put a0 .nextPC _) .x10 _) .PC _).regs.get? .x10 = _
    rw [read_put_other _ _ _ _ (by decide),read_put]
  · unfold a2
    change (put (put (put a1 .nextPC _) .x11 _) .PC _).regs.get? .x11 = _
    rw [read_put_other _ _ _ _ (by decide),read_put]
  · unfold a2
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    unfold a1
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    unfold a0
    change (put (put (put t .nextPC _) .x20 _) .PC _).regs.get? .x20 = _
    rw [read_put_other _ _ _ _ (by decide),read_put]
  · intro r fixed
    rcases fixed with rfl | rfl | rfl | rfl | rfl <;>
      unfold a2 a1 a0 <;>
      rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
        register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
        register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem fresh_fits_tail {p : Placement} {s t : Machine} {base : Address} {bucket : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t) (present : SavedPresence t)
    (input2 : t.regs.get? .x2 = some (localStack s).base)
    (pc : t.regs.get? .PC = some (base + 138#64))
    (input20 : t.regs.get? .x20 = some (bucket)) :
    ∃ u trace, Replay base (continuation s) t trace u ∧ trace.length = 3 ∧ Frame p s u ∧ SavedPresence u ∧
      u.regs.get? .PC = some (childPC base .fits) ∧ u.mem = t.mem ∧
      u.regs.get? .x1 = some (resumePC base 142) ∧
      u.regs.get? .x12 = some (bucket) ∧
      u.regs.get? .x13 = some (0) ∧
      (∀ r, r = .x2 ∨ r = .x9 ∨ r = .x10 ∨ r = .x11 ∨ r = .x18 ∨ r = .x19 ∨ r = .x20 ∨ r = .x26 → u.regs.get? r = t.regs.get? r) ∧
      (SafeReplay p s base t trace u ∧ PeerReplay p s base t trace u) ∧ trace = newFitsTailTrace base := by
  let i0 : SiteIndex := ⟨52, by decide⟩
  let i1 : SiteIndex := ⟨53, by decide⟩
  let i2 : SiteIndex := ⟨54, by decide⟩
  let a0 := registerStep base i0 t (.Regidx 12) (bucket)
  have f0 : Frame p s a0 := register_frame frame _ _ (by decide)
  have pc1 : a0.regs.get? .PC = some (sitePC base i1) :=
    (register_pc _ _ _ _ _).trans (congrArg some (following base _ _ (by decide)))
  have step0 := move_register entry frame i0 pc (.Regidx 20) (.Regidx 12) (bucket) rfl input20
  let a1 := registerStep base i1 a0 (.Regidx 13) (0)
  have f1 : Frame p s a1 := register_frame f0 _ _ (by decide)
  have pc2 : a1.regs.get? .PC = some (sitePC base i2) :=
    (register_pc _ _ _ _ _).trans (congrArg some (following base _ _ (by decide)))
  have step1 := add_register_immediate entry f0 i1 pc1 (.Regidx 0) (.Regidx 13) 0 0 rfl rfl
  change NativeStep base a0 _ (registerStep base i1 a0 (.Regidx 13) (0#64 + 0#64)) at step1
  rw [BitVec.zero_add] at step1
  let u := entered base .fits 142 a1
  obtain ⟨call,post,loc,link,noWrite⟩ := fits_call (i := i2) (offset := 142) entry f1 pc2 rfl rfl
  have sp0 : a0.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans input2
  have sp1 : a1.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans sp0
  have spU : u.regs.get? .x2 = some (localStack s).base := by
    unfold u entered
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    exact sp1
  have safe := SafeReplay.callerLocal entry i0 frame input2 pc rfl rfl step0
      (SafeReplay.callerLocal entry i1 f0 sp0 pc1 rfl rfl step1
      (SafeReplay.callerLocal entry i2 f1 sp1 pc2 rfl rfl call
      (.done ⟨stack_at_depth entry (n := 144) (by decide) spU,post⟩)))
  have peer := PeerReplay.callerLocal entry i0 frame pc rfl rfl step0
      (PeerReplay.callerLocal entry i1 f0 pc1 rfl rfl step1
      (PeerReplay.callerLocal entry i2 f1 pc2 rfl rfl call
      (.done _)))
  refine ⟨u,_,.next (caller_running entry i0 pc) step0 (
    .next (caller_running entry i1 pc1) step1 (
    .next (caller_running entry i2 pc2) call (.done _))),
    rfl,post,((present.step _ _ _ _).step _ _ _ _).enter _ .fits 142,loc,noWrite.trans ((register_memory base i1 a0 _ _).trans (register_memory base i0 t _ _)),link,?_, ?_, ?_,⟨safe,peer⟩,rfl⟩
  · unfold u entered
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    unfold a1
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    unfold a0
    change (put (put (put t .nextPC _) .x12 _) .PC _).regs.get? .x12 = _
    rw [read_put_other _ _ _ _ (by decide),read_put]
  · unfold u entered
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    unfold a1
    change (put (put (put a0 .nextPC _) .x13 _) .PC _).regs.get? .x13 = _
    rw [read_put_other _ _ _ _ (by decide),read_put]
  · intro r fixed
    rcases fixed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      unfold u entered a1 a0 <;>
      rw [read_put_other _ _ _ _ (by decide),
        read_put_other _ _ _ _ (by decide),
        read_put_other _ _ _ _ (by decide),
        register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
        register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem existing_fits_prepared {p : Placement} {s t : Machine} {base excluded : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t) (present : SavedPresence t)
    (pc : t.regs.get? .PC = some (base + 98#64))
    (sp : t.regs.get? .x2 = some (localStack s).base)
    (ctx : t.regs.get? .x26 = some (scratchBase s))
    (old : t.regs.get? .x19 = some excluded)
    (bucketSpan : SpanOf (Readable p s) (excluded + 105#64) 1) :
    let bucket : Address := ((view p t).byteAt (excluded + 105#64)).zeroExtend 64
    ∃ u trace, Replay base (continuation s) t trace u ∧ trace.length = 5 ∧ Frame p s u ∧ SavedPresence u ∧
      u.regs.get? .PC = some (childPC base .fits) ∧ u.regs.get? .x1 = some (resumePC base 108) ∧
      u.regs.get? .x10 = some (scratchBase s) ∧
      u.regs.get? .x11 = some ((endpointBuffer s).base) ∧
      u.regs.get? .x12 = some (bucket) ∧
      u.regs.get? .x13 = some (excluded) ∧
      u.mem = t.mem ∧
      (∀ r, r = .x2 ∨ r = .x9 ∨ r = .x18 ∨ r = .x19 ∨ r = .x26 ∨ r = .x20 →
        u.regs.get? r = t.regs.get? r) ∧
      (SafeReplay p s base t trace u ∧ PeerReplay p s base t trace u) ∧ trace = knownFitsPrepareTrace base excluded := by
  dsimp only
  obtain ⟨middle,first,head,hLen,stable,midPresent,loc,mem,ctxArg,candidate,kept,headCert,headCertTrace⟩ := existing_fits_head entry frame present pc sp ctx
  have excluded' : middle.regs.get? .x19 = some excluded := (kept _ (by simp)).trans old
  obtain ⟨u,second,tail,tLen,post,postPresent,atChild,mem',link,bucket,exclude,kept',tailCert,tailCertTrace⟩ :=
    existing_fits_tail entry stable midPresent ((kept .x2 (by simp)).trans sp) loc excluded' bucketSpan
  have views : view p middle = view p t := by unfold view; rw [mem]
  rw [views] at bucket
  refine ⟨u,first ++ second,head.append tail,by rw [List.length_append,hLen,tLen],post,postPresent,atChild,link,(kept' _ (by simp)).trans ctxArg,
    (kept' _ (by simp)).trans candidate,bucket,exclude,mem'.trans mem,?_,⟨headCert.1.append tailCert.1,headCert.2.append tailCert.2⟩,by rw [headCertTrace,tailCertTrace,knownFitsPrepareTrace]⟩
  intro r fixed
  exact (kept' r (by rcases fixed with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)).trans (kept r
    (by rcases fixed with rfl | rfl | rfl | rfl | rfl | rfl <;> simp))

theorem fresh_fits_prepared {p : Placement} {s t : Machine} {base bucket : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t) (present : SavedPresence t)
    (pc : t.regs.get? .PC = some (base + 132#64))
    (sp : t.regs.get? .x2 = some (localStack s).base)
    (ctx : t.regs.get? .x26 = some (scratchBase s))
    (counted : t.regs.get? .x10 = some bucket)
     :

    ∃ u trace, Replay base (continuation s) t trace u ∧ trace.length = 6 ∧ Frame p s u ∧ SavedPresence u ∧
      u.regs.get? .PC = some (childPC base .fits) ∧ u.regs.get? .x1 = some (resumePC base 142) ∧
      u.regs.get? .x10 = some (scratchBase s) ∧
      u.regs.get? .x11 = some ((endpointBuffer s).base) ∧
      u.regs.get? .x12 = some (bucket) ∧
      u.regs.get? .x13 = some (0) ∧
      u.regs.get? .x20 = some (bucket) ∧
      u.mem = t.mem ∧
      (∀ r, r = .x2 ∨ r = .x9 ∨ r = .x18 ∨ r = .x19 ∨ r = .x26 →
        u.regs.get? r = t.regs.get? r) ∧
      (SafeReplay p s base t trace u ∧ PeerReplay p s base t trace u) ∧ trace = newFitsPrepareTrace base := by
  obtain ⟨middle,first,head,hLen,stable,midPresent,loc,mem,ctxArg,candidate,bucket,kept,headCert,headCertTrace⟩ := fresh_fits_head entry frame present pc sp ctx counted
  obtain ⟨u,second,tail,tLen,post,postPresent,atChild,mem',link,bucket',exclude,kept',tailCert,tailCertTrace⟩ :=
    fresh_fits_tail entry stable midPresent ((kept .x2 (by simp)).trans sp) loc bucket
  refine ⟨u,first ++ second,head.append tail,by rw [List.length_append,hLen,tLen],post,postPresent,atChild,link,(kept' _ (by simp)).trans ctxArg,
    (kept' _ (by simp)).trans candidate,bucket',exclude,(kept' _ (by simp)).trans bucket,mem'.trans mem,?_,⟨headCert.1.append tailCert.1,headCert.2.append tailCert.2⟩,by rw [headCertTrace,tailCertTrace,newFitsPrepareTrace]⟩
  intro r fixed
  exact (kept' r (by rcases fixed with rfl | rfl | rfl | rfl | rfl <;> simp)).trans (kept r
    (by rcases fixed with rfl | rfl | rfl | rfl | rfl <;> simp))

end Discv5.NodeAdd.RISCV64
