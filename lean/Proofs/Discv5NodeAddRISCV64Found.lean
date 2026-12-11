import Proofs.Discv5NodeAddRISCV64Prepare
import Proofs.Discv5NodeAddRISCV64RootPeer
import Proofs.Discv5NodeAddRISCV64Find
import Proofs.Discv5NodeAddRISCV64SavedPresence
import Proofs.Discv5NodeAddRISCV64Copy
import Proofs.Discv5SetEndpointRISCV64SitePeer

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.SetEndpoint.RISCV64 (aligned_add branchTaken mappedBytes_congr_at)
open Discv5.RISCV64.LinkedFetch (offset_in_region)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

private def setFound : SiteIndex := ⟨32, by decide⟩
private def testFound : SiteIndex := ⟨33, by decide⟩
private def loadOldSequence : SiteIndex := ⟨34, by decide⟩
private def loadNewSequence : SiteIndex := ⟨35, by decide⟩
private def testSequence : SiteIndex := ⟨36, by decide⟩
private def bucketStart : SiteIndex := ⟨46, by decide⟩

def foundBranchTrace (base : Address) : List Discv5.Bucket.RISCV64.Access :=
  [quietEvent base setFound, quietEvent base testFound]

theorem found_branch {p : Placement} {s t : Machine} {base slot : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (sp : t.regs.get? .x2 = some (localStack s).base)
    (pc : t.regs.get? .PC = some (resumePC base 76))
    (value : t.regs.get? .x10 = some slot) :
    ∃ u trace, (SavedPresence t → SavedPresence u) ∧ Replay base (continuation s) t trace u ∧ trace.length = 2 ∧ Frame p s u ∧
      u.regs.get? .PC = some (if slot = 0#64 then base + 122#64 else base + 86#64) ∧
      u.regs.get? .x19 = some slot ∧ u.mem = t.mem ∧
      (∀ r, r = .x2 ∨ r = .x9 ∨ r = .x10 ∨ r = .x18 ∨ r = .x26 →
        u.regs.get? r = t.regs.get? r) ∧
      (SafeReplay p s base t trace u ∧ PeerReplay p s base t trace u) ∧ trace = foundBranchTrace base := by
  let a := registerStep base setFound t (.Regidx 19) slot
  let target : Address := if slot = 0#64 then base + 122#64 else base + 86#64
  let u := branchState a target
  have fa : Frame p s a := register_frame frame _ _ (by decide)
  have first := move_register entry frame setFound pc (.Regidx 10) (.Regidx 19) slot rfl value
  have branchPC : a.regs.get? .PC = some (sitePC base testFound) := by
    have next : fallPC base setFound = sitePC base testFound := by
      change base + 80#64 + 2#64 = base + 82#64
      rw [BitVec.add_assoc]; rfl
    exact (register_pc _ _ _ _ _).trans (congrArg some next)
  have a19 : a.regs.get? .x19 = some slot := by
    change (put (put (put t .nextPC _) .x19 _) .PC _).regs.get? .x19 = _
    rw [read_put_other _ _ _ _ (by decide),read_put]
  have jump : sitePC base testFound + (40 : BitVec 13).signExtend 64 = sitePC base bucketStart := by
    change base + 82#64 + 40#64 = base + 122#64
    rw [BitVec.add_assoc]; rfl
  have fall : fallPC base testFound = base + 86#64 := by
    change base + 82#64 + 4#64 = base + 86#64
    rw [BitVec.add_assoc]; rfl
  have second := branch_register entry fa testFound branchPC (.Regidx 19) (.Regidx 0) 40 .BEQ rfl slot 0 a19 rfl
    (jump.symm ▸ site_aligned entry bucketStart)
  dsimp only at second
  rw [jump,fall] at second
  have selected : (if branchTaken .BEQ slot 0 then sitePC base bucketStart else base + 86#64) = target := by
    by_cases eq : slot = 0#64 <;> simp [target,branchTaken,eq] <;> rfl
  rw [selected] at second
  have spA : a.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans sp
  have spU : u.regs.get? .x2 = some (localStack s).base := by
    unfold u branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    exact spA
  have safe := SafeReplay.callerLocal entry setFound frame sp pc rfl rfl first
    (SafeReplay.callerLocal entry testFound fa spA branchPC rfl rfl second
      (.done ⟨stack_at_depth entry (n := 144) (by decide) spU,branch_frame fa _⟩))
  have peer := PeerReplay.callerLocal entry setFound frame pc rfl rfl first
    (PeerReplay.callerLocal entry testFound fa branchPC rfl rfl second (.done _))
  refine ⟨u,_,fun present => (present.step _ _ _ _).branch _,.next (caller_running entry setFound pc) first (.next (caller_running entry testFound branchPC)
    second (.done _)),rfl,branch_frame fa _,read_put _ _ _,?_,register_memory _ _ _ _ _,?_,⟨safe,peer⟩,rfl⟩
  · exact (read_put_other _ _ _ _ (by decide)).trans ((read_put_other _ _ _ _ (by decide)).trans a19)
  · intro r keep
    rcases keep with rfl | rfl | rfl | rfl | rfl <;>
      simp only [u,branchState,a] <;>
      rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
        register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]

def sequenceBranchTrace (base slot source : Address) : List Discv5.Bucket.RISCV64.Access :=
  [Discv5.Bucket.RISCV64.observe (sitePC base loadOldSequence) (siteAt loadOldSequence) (slot + 112#64),
    Discv5.Bucket.RISCV64.observe (sitePC base loadNewSequence) (siteAt loadNewSequence) (source + 72#64),
    quietEvent base testSequence]

theorem sequence_branch {p : Placement} {s t : Machine} {base slot : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (sp : t.regs.get? .x2 = some (localStack s).base)
    (pc : t.regs.get? .PC = some (base + 86#64))
    (value : t.regs.get? .x19 = some slot) (enrReg : t.regs.get? .x9 = some (enrBase s))
    (slotSpan : SpanOf (Readable p s) (slot + 112#64) 8) (slotAligned : slot.toNat % 8 = 0) :
    let old := mappedBytes (view p t) (slot + 112#64) 8
    ∃ u trace, (SavedPresence t → SavedPresence u) ∧ Replay base (continuation s) t trace u ∧ trace.length = 3 ∧ Frame p s u ∧
      u.regs.get? .PC = some (if old.toNat < enr.seq.toNat then base + 98#64 else base + 324#64) ∧
      u.mem = t.mem ∧
      (∀ r, r = .x2 ∨ r = .x9 ∨ r = .x10 ∨ r = .x18 ∨ r = .x19 ∨ r = .x26 →
        u.regs.get? r = t.regs.get? r) ∧
      (SafeReplay p s base t trace u ∧ PeerReplay p s base t trace u) ∧ trace = sequenceBranchTrace base slot (enrBase s) := by
  let old := mappedBytes (view p t) (slot + 112#64) 8
  let new := BitVec.ofNat 64 enr.seq.toNat
  let a := registerStep base loadOldSequence t (.Regidx 5) old
  let b := registerStep base loadNewSequence a (.Regidx 6) new
  let target : Address := if old.toNat < enr.seq.toNat then base + 98#64 else base + 324#64
  let u := branchState b target
  have fa : Frame p s a := register_frame frame _ _ (by decide)
  have fb : Frame p s b := register_frame fa _ _ (by decide)
  have first := load_dword entry frame loadOldSequence pc (.Regidx 19) (.Regidx 5) 112 slot rfl value slotSpan
    (aligned_add (by decide) slotAligned (by decide))
  have pa : a.regs.get? .PC = some (sitePC base loadNewSequence) := by
    have next : fallPC base loadOldSequence = sitePC base loadNewSequence := by
      change base + 86#64 + 4#64 = base + 90#64
      rw [BitVec.add_assoc]; rfl
    exact (register_pc _ _ _ _ _).trans (congrArg some next)
  have pb : b.regs.get? .PC = some (sitePC base testSequence) := by
    have next : fallPC base loadNewSequence = sitePC base testSequence := by
      change base + 90#64 + 4#64 = base + 94#64
      rw [BitVec.add_assoc]; rfl
    exact (register_pc _ _ _ _ _).trans (congrArg some next)
  have a9 : a.regs.get? .x9 = some (enrBase s) := by
    unfold a
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact enrReg
  have span : SpanOf (Readable p s) (enrBase s + 72#64) 8 := by
    intro i fit
    refine ⟨enrInput s,by simp [readRegions],?_⟩
    rw [BitVec.add_assoc]
    change (enrInput s).Contains (enrBase s + (BitVec.ofNat 64 72 + BitVec.ofNat 64 i))
    rw [← BitVec.ofNat_add]
    exact offset_in_region (entry.readValid (enrInput s) (by simp [readRegions])) (show 72 + i < 128 by omega)
  have load := load_dword entry fa loadNewSequence pa (.Regidx 9) (.Regidx 6) 72 _ rfl a9 span
    (aligned_add (by decide) entry.enrAligned (by decide))
  have newWord : mappedBytes (view p a) (enrBase s + 72#64) 8 = new := by
    unfold new
    rw [← entry.sequence]
    apply mappedBytes_congr_at
    intro i fit
    apply input_unchanged entry fa (r := enrInput s) (by simp)
    rw [BitVec.add_assoc]
    change (enrInput s).Contains (enrBase s + (BitVec.ofNat 64 72 + BitVec.ofNat 64 i))
    rw [← BitVec.ofNat_add]
    exact offset_in_region (entry.readValid (enrInput s) (by simp [readRegions])) (show 72 + i < 128 by omega)
  change NativeStep base a _ (registerStep base loadNewSequence a (.Regidx 6)
    (mappedBytes (view p a) (enrBase s + 72#64) 8)) at load
  rw [newWord] at load
  have b5 : b.regs.get? .x5 = some old := by
    unfold b
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    change (put (put (put t .nextPC _) .x5 _) .PC _).regs.get? .x5 = _
    rw [read_put_other _ _ _ _ (by decide),read_put]
  have b6 : b.regs.get? .x6 = some new := by
    change (put (put (put a .nextPC _) .x6 _) .PC _).regs.get? .x6 = _
    rw [read_put_other _ _ _ _ (by decide),read_put]
  have jump : sitePC base testSequence + (230 : BitVec 13).signExtend 64 = sitePC base restoreStart := by
    change base + 94#64 + 230#64 = base + 324#64
    rw [BitVec.add_assoc]; rfl
  have fall : fallPC base testSequence = base + 98#64 := by
    change base + 94#64 + 4#64 = base + 98#64
    rw [BitVec.add_assoc]; rfl
  have branch := branch_register entry fb testSequence pb (.Regidx 5) (.Regidx 6) 230 .BGEU rfl old new b5 b6
    (jump.symm ▸ site_aligned entry restoreStart)
  dsimp only at branch
  rw [jump,fall] at branch
  have selected : (if branchTaken .BGEU old new then sitePC base restoreStart else base + 98#64) = target := by
    have newNat : new.toNat = enr.seq.toNat := by
      unfold new
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
      exact UInt64.toNat_lt _
    have compares : branchTaken .BGEU old new = decide (new.toNat ≤ old.toNat) := by
      simp [branchTaken,zopz0zKzJ_u,Sail.BitVec.toNatInt]
    rw [compares]
    simp only [decide_eq_true_eq]
    rw [newNat]
    by_cases fresh : old.toNat < enr.seq.toNat
    · simp [target,fresh,show ¬ enr.seq.toNat ≤ old.toNat by omega]
    · simp [target,fresh,show enr.seq.toNat ≤ old.toNat by omega]
      rfl
  rw [selected] at branch
  have spA : a.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans sp
  have spB : b.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans spA
  have spU : u.regs.get? .x2 = some (localStack s).base := by
    unfold u branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    exact spB
  have oldAddress : (observed t (sitePC base loadOldSequence) (siteAt loadOldSequence)).read =
      some (slot + 112#64,8) := by
    change some ((t.regs.get? .x19).getD 0 + 112#64,8) = _
    rw [value]; rfl
  have newAddress : (observed a (sitePC base loadNewSequence) (siteAt loadNewSequence)).read =
      some (enrBase s + 72#64,8) := by
    change some ((a.regs.get? .x9).getD 0 + 72#64,8) = _
    rw [a9]; rfl
  have oldGrant := caller_word_read_grant entry loadOldSequence oldAddress rfl slotSpan (aligned_add (by decide) slotAligned (by decide))
  have newGrant := caller_word_read_grant entry loadNewSequence newAddress rfl span (aligned_add (by decide) entry.enrAligned (by decide))
  have safe := SafeReplay.next ⟨stack_at_depth entry (n := 144) (by decide) sp,frame⟩ oldGrant.1
    (caller_running entry loadOldSequence pc) first
    (.next ⟨stack_at_depth entry (n := 144) (by decide) spA,fa⟩ newGrant.1
      (caller_running entry loadNewSequence pa) load
      (SafeReplay.callerLocal entry testSequence fb spB pb rfl rfl branch
        (.done ⟨stack_at_depth entry (n := 144) (by decide) spU,branch_frame fb _⟩)))
  have peer := PeerReplay.next first
    (root_peer_step entry frame loadOldSequence pc oldGrant.1 oldGrant.2 first)
    (.next load (root_peer_step entry fa loadNewSequence pa newGrant.1 newGrant.2 load)
      (PeerReplay.callerLocal entry testSequence fb pb rfl rfl branch (.done _)))
  refine ⟨u,_,fun present => ((present.step _ _ _ _).step _ _ _ _).branch _,.next (caller_running entry loadOldSequence pc) first
    (.next (caller_running entry loadNewSequence pa) load
      (.next (caller_running entry testSequence pb) branch (.done _))),rfl,branch_frame fb _,read_put _ _ _,?_,?_,⟨safe,peer⟩,?_⟩
  · change b.mem = t.mem
    exact (register_memory _ _ _ _ _).trans (register_memory _ _ _ _ _)
  · intro r keep
    rcases keep with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [u,branchState,b,a] <;>
      rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
        register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
        register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]

  · simp only [sequenceBranchTrace, observed, quietEvent]
    have oldAt : effectiveAddress t (siteAt loadOldSequence) = slot + 112#64 := by
      change (t.regs.get? .x19).getD 0 + 112#64 = _
      rw [value]; rfl
    have newAt : effectiveAddress a (siteAt loadNewSequence) = enrBase s + 72#64 := by
      change (a.regs.get? .x9).getD 0 + 72#64 = _
      rw [(register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans enrReg]
      rfl
    rw [oldAt, newAt]
    rfl

end Discv5.NodeAdd.RISCV64
