import Proofs.Discv5NodeAddRISCV64FitsPrepare

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.SetEndpoint.RISCV64 (branchTaken)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

private theorem fits_result_branch {p : Placement} {s t : Machine} {base result : Address} {i next : SiteIndex}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (sp : t.regs.get? .x2 = some (localStack s).base)
    (test : regidx) (imm : BitVec 13)
    (oper : (siteAt i).scalar = .BTYPE (imm,.Regidx 0,test,.BEQ))
    (known : Discv5.SetEndpoint.RISCV64.decodeGPR t test = some result)
    (atPC : t.regs.get? .PC = some (sitePC base i))
    (target : sitePC base i + imm.signExtend 64 = sitePC base restoreStart)
    (sequential : (siteAt i).offset + (siteAt i).encoding.width = (siteAt next).offset) :
    let u := branchState t (if result = 0#64 then sitePC base restoreStart else sitePC base next)
    (∃ trace, (SafeReplay p s base t trace u ∧ PeerReplay p s base t trace u) ∧ trace.length = 1 ∧ trace = [quietEvent base i]) ∧ Frame p s u ∧
      u.regs.get? .PC = some (if result = 0#64 then sitePC base restoreStart else sitePC base next) := by
  let selected := if result = 0#64 then sitePC base restoreStart else sitePC base next
  have step := branch_register entry frame i atPC test (.Regidx 0) imm .BEQ oper result 0 known rfl
    (target.symm ▸ site_aligned entry restoreStart)
  change NativeStep base t _ (branchState t (if branchTaken .BEQ result 0 then
    sitePC base i + imm.signExtend 64 else fallPC base i)) at step
  rw [target,following base i next sequential] at step
  have selects : (if branchTaken .BEQ result 0 then sitePC base restoreStart else sitePC base next) = selected := by
    by_cases h : result = 0#64 <;> simp [branchTaken,selected,h] <;> rfl
  rw [selects] at step
  have post := branch_frame frame selected
  have sp' : (branchState t selected).regs.get? .x2 = some (localStack s).base := by
    unfold branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    exact sp
  refine ⟨⟨_,⟨SafeReplay.callerLocal entry i frame sp atPC (by rw [observed,Bucket.RISCV64.observe,oper])
      (by rw [observed,Bucket.RISCV64.observe,oper]) step
      (.done ⟨stack_at_depth entry (n := 144) (by decide) sp',post⟩),
    PeerReplay.callerLocal entry i frame atPC (by rw [observed,Bucket.RISCV64.observe,oper])
      (by rw [observed,Bucket.RISCV64.observe,oper]) step (.done _)⟩,rfl,?_⟩,post,read_put _ _ _⟩
  simp only [observed,quietEvent,Bucket.RISCV64.observe,oper]

theorem fresh_fits_branch {p : Placement} {s t : Machine} {base result : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (sp : t.regs.get? .x2 = some (localStack s).base)
    (atPC : t.regs.get? .PC = some (base + 146#64)) (value : t.regs.get? .x10 = some result) :
    let u := branchState t (if result = 0#64 then base + 324#64 else base + 148#64)
    (∃ trace, (SafeReplay p s base t trace u ∧ PeerReplay p s base t trace u) ∧ trace.length = 1 ∧ trace = [quietEvent base ⟨55,by decide⟩]) ∧ Frame p s u ∧
      u.regs.get? .PC = some (if result = 0#64 then base + 324#64 else base + 148#64) := by
  let current : SiteIndex := ⟨55,by decide⟩
  let next : SiteIndex := ⟨56,by decide⟩
  have target : sitePC base current + (178 : BitVec 13).signExtend 64 = sitePC base restoreStart := by
    unfold sitePC
    rw [BitVec.add_assoc]
    rfl
  exact fits_result_branch (i := current) (next := next) entry frame sp (.Regidx 10) 178 rfl value atPC target (by decide)

def knownFitsBranchTrace (base : Address) (permit : Bool) : List Discv5.Bucket.RISCV64.Access :=
  [quietEvent base ⟨42,by decide⟩, quietEvent base ⟨43,by decide⟩, quietEvent base ⟨44,by decide⟩] ++
    (if permit then [quietEvent base ⟨45,by decide⟩] else [])

theorem existing_fits_branch {p : Placement} {s t : Machine} {base result slot : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (sp : t.regs.get? .x2 = some (localStack s).base)
    (atPC : t.regs.get? .PC = some (base + 112#64))
    (value : t.regs.get? .x10 = some result) (old : t.regs.get? .x19 = some slot) :
    ∃ u trace, (SavedPresence t → SavedPresence u) ∧ Replay base (continuation s) t trace u ∧ trace.length ≤ 4 ∧ Frame p s u ∧
      u.regs.get? .PC = some (if result = 0#64 then base + 324#64 else base + 248#64) ∧
      u.regs.get? .x10 = some slot ∧ u.mem = t.mem ∧
      (∀ r, r = .x2 ∨ r = .x9 ∨ r = .x18 ∨ r = .x19 ∨ r = .x26 → u.regs.get? r = t.regs.get? r) ∧
      (SafeReplay p s base t trace u ∧ PeerReplay p s base t trace u) ∧ trace = knownFitsBranchTrace base (result != 0#64) := by
  let saveResult : SiteIndex := ⟨42,by decide⟩
  let selectSlot : SiteIndex := ⟨43,by decide⟩
  let testResult : SiteIndex := ⟨44,by decide⟩
  let continueCopy : SiteIndex := ⟨45,by decide⟩
  let copyStart : SiteIndex := ⟨89,by decide⟩
  let a := registerStep base saveResult t (.Regidx 5) result
  let b := registerStep base selectSlot a (.Regidx 10) slot
  let c := branchState b (if result = 0#64 then sitePC base restoreStart else sitePC base continueCopy)
  let u := if result = 0#64 then c else branchState c (sitePC base copyStart)
  have fa : Frame p s a := register_frame frame _ _ (by decide)
  have fb : Frame p s b := register_frame fa _ _ (by decide)
  have first := move_register entry frame saveResult atPC (.Regidx 10) (.Regidx 5) _ rfl value
  have pa : a.regs.get? .PC = some (sitePC base selectSlot) :=
    (register_pc _ _ _ _ _).trans (congrArg some (following base _ _ (by decide)))
  have a19 : a.regs.get? .x19 = some slot :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans old
  have second := move_register entry fa selectSlot pa (.Regidx 19) (.Regidx 10) _ rfl a19
  have pb : b.regs.get? .PC = some (sitePC base testResult) :=
    (register_pc _ _ _ _ _).trans (congrArg some (following base _ _ (by decide)))
  have outcome : b.regs.get? .x5 = some result := by
    unfold b
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    change (put (put (put t .nextPC _) .x5 _) .PC _).regs.get? .x5 = _
    rw [read_put_other _ _ _ _ (by decide),read_put]
  have target : sitePC base testResult + (208 : BitVec 13).signExtend 64 = sitePC base restoreStart := by
    unfold sitePC
    rw [BitVec.add_assoc]
    rfl
  have spA : a.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans sp
  have spB : b.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans spA
  have spC : c.regs.get? .x2 = some (localStack s).base := by
    unfold c branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    exact spB
  obtain ⟨⟨events,⟨third,thirdPeer⟩,eventLen,eventExact⟩,fc,pc⟩ := fits_result_branch (i := testResult) (next := continueCopy) entry fb spB
    (.Regidx 5) 208 rfl outcome pb target (by decide)
  have suffix : ∃ trace, (SafeReplay p s base c trace u ∧ PeerReplay p s base c trace u) ∧ trace.length ≤ 1 ∧ trace = (if result = 0#64 then [] else [quietEvent base continueCopy]) ∧ Frame p s u ∧
      u.regs.get? .PC = some (if result = 0#64 then base + 324#64 else base + 248#64) ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → u.regs.get? r = c.regs.get? r := by
    change c.regs.get? .PC = some (if result = 0#64 then sitePC base restoreStart else sitePC base continueCopy) at pc
    by_cases zero : result = 0#64
    · rw [if_pos zero] at pc
      simpa only [u,if_pos zero] using
        (show ∃ trace, (SafeReplay p s base c trace c ∧ PeerReplay p s base c trace c) ∧ trace.length ≤ 1 ∧ trace = [] ∧ Frame p s c ∧
          c.regs.get? .PC = some (sitePC base restoreStart) ∧
          ∀ r, r ≠ .PC → r ≠ .nextPC → c.regs.get? r = c.regs.get? r from
            ⟨[],⟨.done ⟨stack_at_depth entry (n := 144) (by decide) spC,fc⟩,.done _⟩,by decide,rfl,fc,pc,fun _ _ _ => rfl⟩)
    · rw [if_neg zero] at pc
      have linked : sitePC base continueCopy + (128 : BitVec 21).signExtend 64 = sitePC base copyStart := by
        unfold sitePC
        rw [BitVec.add_assoc]
        rfl
      have jump := jump_register_zero entry fc continueCopy pc 128 rfl (linked.symm ▸ site_aligned entry copyStart)
      rw [linked] at jump
      simp only [u,if_neg zero]
      have post := branch_frame fc (sitePC base copyStart)
      have spU : (branchState c (sitePC base copyStart)).regs.get? .x2 = some (localStack s).base := by
        unfold branchState
        rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
        exact spC
      exact ⟨_,⟨SafeReplay.callerLocal entry continueCopy fc spC pc rfl rfl jump
        (.done ⟨stack_at_depth entry (n := 144) (by decide) spU,post⟩),
        PeerReplay.callerLocal entry continueCopy fc pc rfl rfl jump (.done _)⟩,Nat.le_refl _,rfl,post,
        read_put _ _ _,fun r nr nn => (read_put_other _ _ _ _ nr).trans (read_put_other _ _ _ _ nn)⟩
  obtain ⟨tail,⟨tailSafe,tailPeer⟩,tailLen,tailExact,fu,loc,kept⟩ := suffix
  have present (before : SavedPresence t) : SavedPresence u := by
    have third : SavedPresence c := ((before.step _ _ _ _).step _ _ _ _).branch _
    by_cases zero : result = 0#64
    · simpa only [u,if_pos zero] using third
    · simp only [u,if_neg zero]
      exact third.branch _
  have safe := SafeReplay.callerLocal entry saveResult frame sp atPC rfl rfl first
    (SafeReplay.callerLocal entry selectSlot fa spA pa rfl rfl second (third.append tailSafe))
  have peers := PeerReplay.callerLocal entry saveResult frame atPC rfl rfl first
    (PeerReplay.callerLocal entry selectSlot fa pa rfl rfl second (thirdPeer.append tailPeer))
  refine ⟨u,_,present,safe.replay,?_,fu,loc,?_,?_,?_,⟨safe,peers⟩,?_⟩
  · simp only [List.length_cons,List.length_append,eventLen]
    omega
  · rw [kept .x10 (by decide) (by decide)]
    unfold c branchState b
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    change (put (put (put a .nextPC _) .x10 _) .PC _).regs.get? .x10 = _
    rw [read_put_other _ _ _ _ (by decide),read_put]
  · have mem : b.mem = t.mem :=
      (register_memory _ _ _ _ _).trans (register_memory _ _ _ _ _)
    by_cases zero : result = 0#64
    · simp only [u,if_pos zero]; exact mem
    · simp only [u,if_neg zero]; exact mem
  · intro r fixed
    rcases fixed with rfl | rfl | rfl | rfl | rfl <;> rw [kept _ (by decide) (by decide)] <;>
      unfold c branchState b a <;>
      rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
        register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
        register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]

  · simp only [knownFitsBranchTrace, eventExact, tailExact]
    by_cases zero : result = 0#64
    · have notPermit : (result != 0#64) = false := by simp [zero]
      simp only [if_pos zero,notPermit,Bool.false_eq_true,if_false]
      rfl
    · have permit := bne_iff_ne.mpr zero
      simp only [if_neg zero,permit,if_true]
      rfl

end Discv5.NodeAdd.RISCV64
