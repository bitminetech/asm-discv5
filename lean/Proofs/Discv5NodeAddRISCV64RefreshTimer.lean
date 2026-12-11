import Proofs.Discv5NodeAddRISCV64PayloadPrepare
import Proofs.Discv5NodeAddRISCV64Branch

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.RISCV64.LinkedFetch (offset_in_region)
open Discv5.SetEndpoint.RISCV64 (aligned_add branchTaken)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

private def stateLoad : SiteIndex := ⟨84,by decide⟩
private def timerLoad : SiteIndex := ⟨85,by decide⟩
private def timerTest : SiteIndex := ⟨86,by decide⟩
private def timerValue : SiteIndex := ⟨87,by decide⟩
private def timerSave : SiteIndex := ⟨88,by decide⟩
private def copyStart : SiteIndex := ⟨89,by decide⟩

def refreshTimerTrace (base scratch state previous : Address) : List Discv5.Bucket.RISCV64.Access :=
  [{quietEvent base stateLoad with read := some (scratch + 8#64,8)},
    {quietEvent base timerLoad with read := some (state + 168#64,8)},
    quietEvent base timerTest] ++
  (if previous = 0#64 then [quietEvent base timerValue,
    {quietEvent base timerSave with write := some (state + 168#64,8)}] else [])

theorem refresh_timer {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (sp : t.regs.get? .x2 = some (localStack s).base)
    (pc : t.regs.get? .PC = some (base + 228#64))
    (scratchReg : t.regs.get? .x26 = some (scratchBase s))
    (nowReg : t.regs.get? .x5 = some (now p s)) :
    let a := registerStep base stateLoad t (.Regidx 6) (stateBase p s)
    let previous := mappedBytes (view p t) (stateBase p s + 168#64) 8
    let b := registerStep base timerLoad a (.Regidx 7) previous
    let c := branchState b (if previous = 0#64 then base + 240#64 else base + 248#64)
    let d := registerStep base timerValue c (.Regidx 5) (now p s + 1000#64)
    let u := if previous = 0#64 then storedWord p base timerSave d (stateBase p s + 168#64) (now p s + 1000#64) else c
    (∃ trace, (SafeReplay p s base t trace u ∧ PeerReplay p s base t trace u) ∧ trace.length ≤ 5 ∧ trace = refreshTimerTrace base (scratchBase s) (stateBase p s) previous) ∧ Frame p s u ∧
      u.regs.get? .PC = some (base + 248#64) ∧
      (∀ r, r = .x2 ∨ r = .x9 ∨ r = .x18 ∨ r = .x19 → u.regs.get? r = t.regs.get? r) := by
  let a := registerStep base stateLoad t (.Regidx 6) (stateBase p s)
  let previous := mappedBytes (view p t) (stateBase p s + 168#64) 8
  let b := registerStep base timerLoad a (.Regidx 7) previous
  let c := branchState b (if previous = 0#64 then base + 240#64 else base + 248#64)
  let d := registerStep base timerValue c (.Regidx 5) (now p s + 1000#64)
  have fa : Frame p s a := register_frame frame _ _ (by decide)
  have fb : Frame p s b := register_frame fa _ _ (by decide)
  have fc : Frame p s c := branch_frame fb _
  have fd : Frame p s d := register_frame fc _ _ (by decide)
  have pa : a.regs.get? .PC = some (sitePC base timerLoad) :=
    (register_pc _ _ _ _ _).trans (congrArg some (following base _ _ (by decide)))
  have pb : b.regs.get? .PC = some (sitePC base timerTest) :=
    (register_pc _ _ _ _ _).trans (congrArg some (following base _ _ (by decide)))
  have pd : d.regs.get? .PC = some (sitePC base timerSave) :=
    (register_pc _ _ _ _ _).trans (congrArg some (following base _ _ (by decide)))
  obtain ⟨span,_⟩ := read_input_word entry frame (r := scratch s) (by simp)
    (entry.readValid (scratch s) (by simp [readRegions])) 8 (by change 16 ≤ 32; decide)
  have first := load_dword entry frame stateLoad pc (.Regidx 26) (.Regidx 6) 8 _ rfl scratchReg span
    (aligned_add (by decide) entry.scratchAligned (by decide))
  change NativeStep base t _ (registerStep base stateLoad t (.Regidx 6)
    (mappedBytes (view p t) (scratchBase s + 8#64) 8)) at first
  rw [state_pointer entry frame] at first
  have addr : a.regs.get? .x6 = some (stateBase p s) := by
    change (put (put (put t .nextPC _) .x6 _) .PC _).regs.get? .x6 = _
    rw [read_put_other _ _ _ _ (by decide),read_put]
  have timerSpan : SpanOf (Readable p s) (stateBase p s + 168#64) 8 := by
    intro i hi
    refine ⟨stateHeader p s,by simp [readRegions],?_⟩
    rw [BitVec.add_assoc]
    change (stateHeader p s).Contains (stateBase p s + (BitVec.ofNat 64 168 + BitVec.ofNat 64 i))
    rw [← BitVec.ofNat_add]
    exact offset_in_region (entry.readValid (stateHeader p s) (by simp [readRegions])) (show 168 + i < 2096 by omega)
  have aligned : (stateBase p s + 168#64).toNat % 8 = 0 := aligned_add (by decide) entry.stateAligned (by decide)
  have second := load_dword entry fa timerLoad pa (.Regidx 6) (.Regidx 7) 168 _ rfl addr timerSpan aligned
  have maps : view p a = view p t := by unfold view; rw [register_memory]
  change NativeStep base a _ (registerStep base timerLoad a (.Regidx 7)
    (mappedBytes (view p a) (stateBase p s + 168#64) 8)) at second
  rw [maps] at second
  have word : b.regs.get? .x7 = some previous := by
    change (put (put (put a .nextPC _) .x7 _) .PC _).regs.get? .x7 = _
    rw [read_put_other _ _ _ _ (by decide),read_put]
  have jump : sitePC base timerTest + (12 : BitVec 13).signExtend 64 = sitePC base copyStart := by
    change base + 236#64 + 12#64 = base + 248#64
    rw [BitVec.add_assoc]; rfl
  have fall : fallPC base timerTest = base + 240#64 := by
    change base + 236#64 + 4#64 = base + 240#64
    rw [BitVec.add_assoc]; rfl
  have third := branch_register entry fb timerTest pb (.Regidx 7) (.Regidx 0) 12 .BNE rfl previous 0 word rfl
    (jump.symm ▸ site_aligned entry copyStart)
  dsimp only at third
  rw [jump,fall] at third
  have selected : (if branchTaken .BNE previous 0 then sitePC base copyStart else base + 240#64) =
      (if previous = 0#64 then base + 240#64 else base + 248#64) := by
    by_cases eq : previous = 0#64 <;> simp [branchTaken,eq] <;> rfl
  rw [selected] at third
  have ran : Replay base (continuation s) t _ c := .next (caller_running entry stateLoad pc) first
    (.next (caller_running entry timerLoad pa) second (.next (caller_running entry timerTest pb) third (.done _)))
  have cFixed (r : Register) (fixed : r = .x2 ∨ r = .x9 ∨ r = .x18 ∨ r = .x19 ∨ r = .x5) :
      c.regs.get? r = t.regs.get? r := by
    rcases fixed with rfl | rfl | rfl | rfl | rfl <;>
      unfold c branchState b a <;>
      rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
        register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
        register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
  have spA : a.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans sp
  have spB : b.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans spA
  have spC := (cFixed .x2 (by simp)).trans sp
  have stateAddr : (observed t (sitePC base stateLoad) (siteAt stateLoad)).read =
      some (scratchBase s + 8#64,8) := by
    change some ((t.regs.get? .x26).getD 0 + 8#64,8) = _
    rw [scratchReg]; rfl
  have timerAddr : (observed a (sitePC base timerLoad) (siteAt timerLoad)).read =
      some (stateBase p s + 168#64,8) := by
    change some ((a.regs.get? .x6).getD 0 + 168#64,8) = _
    rw [addr]; rfl
  have stateGrant := caller_word_read_grant entry stateLoad stateAddr rfl span
    (aligned_add (by decide) entry.scratchAligned (by decide))
  have timerGrant := caller_word_read_grant entry timerLoad timerAddr rfl timerSpan aligned
  have safe := SafeReplay.next ⟨stack_at_depth entry (n := 144) (by decide) sp,frame⟩ stateGrant.1
    (caller_running entry stateLoad pc) first
    (.next ⟨stack_at_depth entry (n := 144) (by decide) spA,fa⟩ timerGrant.1
      (caller_running entry timerLoad pa) second
      (SafeReplay.callerLocal entry timerTest fb spB pb rfl rfl third
        (.done ⟨stack_at_depth entry (n := 144) (by decide) spC,fc⟩)))
  have peers := PeerReplay.next first (root_peer_step entry frame stateLoad pc stateGrant.1 stateGrant.2 first)
    (.next second (root_peer_step entry fa timerLoad pa timerGrant.1 timerGrant.2 second)
      (PeerReplay.callerLocal entry timerTest fb pb rfl rfl third (.done _)))
  have firstAddr : effectiveAddress t (siteAt stateLoad) = scratchBase s + 8#64 := by
    change (t.regs.get? .x26).getD 0 + 8#64 = _
    rw [scratchReg]; rfl
  have secondAddr : effectiveAddress a (siteAt timerLoad) = stateBase p s + 168#64 := by
    change (a.regs.get? .x6).getD 0 + 168#64 = _
    rw [addr]; rfl
  let u := if previous = 0#64 then storedWord p base timerSave d (stateBase p s + 168#64) (now p s + 1000#64) else c
  change (∃ trace, (SafeReplay p s base t trace u ∧ PeerReplay p s base t trace u) ∧ trace.length ≤ 5 ∧ trace = refreshTimerTrace base (scratchBase s) (stateBase p s) previous) ∧ Frame p s u ∧
    u.regs.get? .PC = some (base + 248#64) ∧
    (∀ r, r = .x2 ∨ r = .x9 ∨ r = .x18 ∨ r = .x19 → u.regs.get? r = t.regs.get? r)
  by_cases zero : previous = 0#64
  · rw [show u = storedWord p base timerSave d (stateBase p s + 168#64) (now p s + 1000#64) from if_pos zero]
    have cPC : c.regs.get? .PC = some (sitePC base timerValue) := by
      rw [show c.regs.get? .PC = some (if previous = 0#64 then base + 240#64 else base + 248#64) from read_put _ _ _,if_pos zero]
      rfl
    have temp : c.regs.get? .x5 = some (now p s) :=
      (cFixed .x5 (by simp)).trans nowReg
    have fourth := add_register_immediate entry fc timerValue cPC (.Regidx 5) (.Regidx 5) 1000 _ rfl temp
    have d6 : d.regs.get? .x6 = some (stateBase p s) := by
      unfold d c branchState b
      rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
        read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
        register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact addr
    have d5 : d.regs.get? .x5 = some (now p s + 1000#64) := by
      change (put (put (put c .nextPC _) .x5 _) .PC _).regs.get? .x5 = _
      rw [read_put_other _ _ _ _ (by decide),read_put]
    have writes : SpanOf (Writable p s) (stateBase p s + 168#64) 8 := by
      intro j width
      exact ⟨refreshLoan p s,by simp [writeRegions],offset_in_region
        (entry.writeValid (refreshLoan p s) (by simp [writeRegions])) width⟩
    obtain ⟨fifth,post⟩ := store_dword entry fd timerSave pd (.Regidx 5) (.Regidx 6) 168 _ _ rfl d6 d5 writes aligned
    have spD : d.regs.get? .x2 = some (localStack s).base :=
      (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans spC
    have spFinal : (storedWord p base timerSave d (stateBase p s + 168#64) (now p s + 1000#64)).regs.get? .x2 =
        some (localStack s).base := by
      unfold storedWord
      rw [read_put_other _ _ _ _ (by decide),Discv5.Bucket.RISCV64.word_regs,read_put_other _ _ _ _ (by decide)]
      exact spD
    have storeAddr : (observed d (sitePC base timerSave) (siteAt timerSave)).write =
        some (stateBase p s + 168#64,8) := by
      change some ((d.regs.get? .x6).getD 0 + 168#64,8) = _
      rw [d6]; rfl
    have grant := caller_word_write_grant entry timerSave rfl storeAddr writes aligned
    have safeTail := SafeReplay.callerLocal entry timerValue fc spC cPC rfl rfl fourth
      (.next ⟨stack_at_depth entry (n := 144) (by decide) spD,fd⟩ grant.1
        (caller_running entry timerSave pd) fifth
        (.done ⟨stack_at_depth entry (n := 144) (by decide) spFinal,post⟩))
    have peerTail := PeerReplay.callerLocal entry timerValue fc cPC rfl rfl fourth
      (.next fifth (root_peer_step entry fd timerSave pd grant.1 grant.2 fifth) (.done _))
    refine ⟨⟨_,⟨safe.append safeTail,peers.append peerTail⟩,by simp only [List.length_append,List.length_cons,List.length_nil]; decide,?_⟩,post,?_,?_⟩
    · have finalAddr : effectiveAddress d (siteAt timerSave) = stateBase p s + 168#64 := by
        change (d.regs.get? .x6).getD 0 + 168#64 = _
        rw [d6]; rfl
      simp only [refreshTimerTrace,if_pos zero,observed,firstAddr,secondAddr,finalAddr]
      rfl
    · refine (read_put _ _ _).trans (congrArg some ?_)
      change base + 244#64 + 4#64 = base + 248#64
      rw [BitVec.add_assoc]; rfl
    · intro r fixed
      have same := cFixed r (by rcases fixed with rfl | rfl | rfl | rfl <;> simp)
      rcases fixed with rfl | rfl | rfl | rfl <;>
        unfold storedWord d <;>
        rw [read_put_other _ _ _ _ (by decide),Discv5.Bucket.RISCV64.word_regs,read_put_other _ _ _ _ (by decide),
          register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)] <;> exact same
  · rw [show u = c from if_neg zero]
    refine ⟨⟨_,⟨safe,peers⟩,by change 3 ≤ 5; decide,?_⟩,fc,?_,fun r fixed => cFixed r (by rcases fixed with rfl | rfl | rfl | rfl <;> simp)⟩
    · simp only [refreshTimerTrace,if_neg zero,observed,firstAddr,secondAddr]
      rfl
    · change c.regs.get? .PC = some (base + 248#64)
      rw [show c.regs.get? .PC = some (if previous = 0#64 then base + 240#64 else base + 248#64) from read_put _ _ _,if_neg zero]

end Discv5.NodeAdd.RISCV64
