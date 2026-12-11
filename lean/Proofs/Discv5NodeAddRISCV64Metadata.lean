import Proofs.Discv5NodeAddRISCV64RefreshTimer

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view word_regs)
open Discv5.SetEndpoint.RISCV64 (aligned_add)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

private def markerStore : SiteIndex := ⟨79,by decide⟩
private def bucketStore : SiteIndex := ⟨80,by decide⟩
private def clockLoad : SiteIndex := ⟨81,by decide⟩
private def addedStore : SiteIndex := ⟨82,by decide⟩
private def queriedStore : SiteIndex := ⟨83,by decide⟩

def installMetadataTrace (base dest scratch : Address) : List Discv5.Bucket.RISCV64.Access :=
  [{quietEvent base markerStore with write := some (dest + 104#64,1)},
    {quietEvent base bucketStore with write := some (dest + 105#64,1)},
    {quietEvent base clockLoad with read := some (scratch + 24#64,8)},
    {quietEvent base addedStore with write := some (dest + 120#64,8)},
    {quietEvent base queriedStore with write := some (dest + 128#64,8)}]

theorem install_metadata {p : Placement} {s t : Machine} {base : Address} {i : Nat} {marker bucket : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t) (fit : i < 442)
    (sp : t.regs.get? .x2 = some (localStack s).base)
    (pc : t.regs.get? .PC = some (resumePC base 204))
    (slot : t.regs.get? .x19 = some (slotAddress (tableView p s) i))
    (markerReg : t.regs.get? .x21 = some marker) (bucketReg : t.regs.get? .x20 = some bucket)
    (ctx : t.regs.get? .x26 = some (scratchBase s)) :
    let dest := slotAddress (tableView p s) i
    let a := storedByte p base markerStore t (dest + 104#64) marker
    let b := storedByte p base bucketStore a (dest + 105#64) bucket
    let d := registerStep base clockLoad b (.Regidx 5) (now p s)
    let e := storedWord p base addedStore d (dest + 120#64) (now p s)
    let u := storedWord p base queriedStore e (dest + 128#64) (now p s)
    (∃ trace, (SafeReplay p s base t trace u ∧ PeerReplay p s base t trace u) ∧ trace.length = 5 ∧ trace = installMetadataTrace base dest (scratchBase s)) ∧ Frame p s u ∧
      u.regs.get? .PC = some (base + 228#64) ∧ u.regs.get? .x5 = some (now p s) ∧
      (∀ r, r = .x2 ∨ r = .x9 ∨ r = .x18 ∨ r = .x19 ∨ r = .x26 → u.regs.get? r = t.regs.get? r) := by
  let dest := slotAddress (tableView p s) i
  let a := storedByte p base markerStore t (dest + 104#64) marker
  let b := storedByte p base bucketStore a (dest + 105#64) bucket
  let d := registerStep base clockLoad b (.Regidx 5) (now p s)
  let e := storedWord p base addedStore d (dest + 120#64) (now p s)
  let u := storedWord p base queriedStore e (dest + 128#64) (now p s)
  obtain ⟨first,fa⟩ := store_byte entry frame markerStore pc (.Regidx 21) (.Regidx 19) 104 dest marker
    rfl slot markerReg (slot_write_byte entry fit 104 (by decide))
  have pa : a.regs.get? .PC = some (sitePC base bucketStore) :=
    (read_put _ _ _).trans (congrArg some (following base _ _ (by decide)))
  have a19 : a.regs.get? .x19 = some dest := by
    unfold a storedByte
    rw [read_put_other _ _ _ _ (by decide)]
    change (put t .nextPC _).regs.get? .x19 = _
    rw [read_put_other _ _ _ _ (by decide)]
    exact slot
  have a20 : a.regs.get? .x20 = some bucket := by
    unfold a storedByte
    rw [read_put_other _ _ _ _ (by decide)]
    change (put t .nextPC _).regs.get? .x20 = _
    rw [read_put_other _ _ _ _ (by decide)]
    exact bucketReg
  obtain ⟨second,fb⟩ := store_byte entry fa bucketStore pa (.Regidx 20) (.Regidx 19) 105 dest bucket
    rfl a19 a20 (slot_write_byte entry fit 105 (by decide))
  have pb : b.regs.get? .PC = some (sitePC base clockLoad) :=
    (read_put _ _ _).trans (congrArg some (following base _ _ (by decide)))
  have byteKept (r : Register) (fixed : r ≠ .PC) (notNext : r ≠ .nextPC) :
      b.regs.get? r = t.regs.get? r := by
    have keep (k : Machine) (ix : SiteIndex) (addr val : Address) :
        (storedByte p base ix k addr val).regs.get? r = k.regs.get? r := by
      unfold storedByte
      rw [read_put_other _ _ _ _ fixed]
      change (put k .nextPC _).regs.get? r = _
      rw [read_put_other _ _ _ _ notNext]
    exact (keep a _ _ _).trans (keep t _ _ _)
  have b26 : b.regs.get? .x26 = some (scratchBase s) :=
    (byteKept .x26 (by decide) (by decide)).trans ctx
  obtain ⟨span,same⟩ := read_input_word entry fb (r := scratch s) (by simp)
    (entry.readValid (scratch s) (by simp [readRegions])) 24 (by change 32 ≤ 32; decide)
  have third := load_dword entry fb clockLoad pb (.Regidx 26) (.Regidx 5) 24 _ rfl b26 span
    (aligned_add (by decide) entry.scratchAligned (by decide))
  change mappedBytes (view p b) (scratchBase s + 24#64) 8 = now p s at same
  change NativeStep base b _ (registerStep base clockLoad b (.Regidx 5)
    (mappedBytes (view p b) (scratchBase s + 24#64) 8)) at third
  rw [same] at third
  have fd : Frame p s d := register_frame fb _ _ (by decide)
  have pd : d.regs.get? .PC = some (sitePC base addedStore) :=
    (register_pc _ _ _ _ _).trans (congrArg some (following base _ _ (by decide)))
  have d19 : d.regs.get? .x19 = some dest :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans
      ((byteKept .x19 (by decide) (by decide)).trans slot)
  have d5 : d.regs.get? .x5 = some (now p s) := by
    change (put (put (put b .nextPC _) .x5 _) .PC _).regs.get? .x5 = _
    rw [read_put_other _ _ _ _ (by decide),read_put]
  obtain ⟨loan,aligned⟩ := slot_write_word entry fit 120 (by decide) (by decide)
  obtain ⟨fourth,fe⟩ := store_dword entry fd addedStore pd (.Regidx 5) (.Regidx 19) 120 dest (now p s)
    rfl d19 d5 loan aligned
  have pe : e.regs.get? .PC = some (sitePC base queriedStore) :=
    (read_put _ _ _).trans (congrArg some (following base _ _ (by decide)))
  have wordKept (k : Machine) (ix : SiteIndex) (addr val : Address) (r : Register)
      (fixed : r ≠ .PC) (notNext : r ≠ .nextPC) :
      (storedWord p base ix k addr val).regs.get? r = k.regs.get? r := by
    unfold storedWord
    rw [read_put_other _ _ _ _ fixed,word_regs,read_put_other _ _ _ _ notNext]
  have e19 : e.regs.get? .x19 = some dest := (wordKept d addedStore _ _ .x19 (by decide) (by decide)).trans d19
  have e5 : e.regs.get? .x5 = some (now p s) := (wordKept d addedStore _ _ .x5 (by decide) (by decide)).trans d5
  obtain ⟨loan',aligned'⟩ := slot_write_word entry fit 128 (by decide) (by decide)
  obtain ⟨fifth,post⟩ := store_dword entry fe queriedStore pe (.Regidx 5) (.Regidx 19) 128 dest (now p s)
    rfl e19 e5 loan' aligned'
  have a2 : a.regs.get? .x2 = some (localStack s).base := by
    unfold a storedByte
    rw [read_put_other _ _ _ _ (by decide)]
    change (put t .nextPC _).regs.get? .x2 = _
    rw [read_put_other _ _ _ _ (by decide)]
    exact sp
  have b2 := (byteKept .x2 (by decide) (by decide)).trans sp
  have d2 : d.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans b2
  have e2 : e.regs.get? .x2 = some (localStack s).base := (wordKept d addedStore _ _ .x2 (by decide) (by decide)).trans d2
  have u2 : u.regs.get? .x2 = some (localStack s).base := (wordKept e queriedStore _ _ .x2 (by decide) (by decide)).trans e2
  have markerStoreAddress : (observed t (sitePC base markerStore) (siteAt markerStore)).write =
      some (dest + 104#64,1) := by
    change some ((t.regs.get? .x19).getD 0 + 104#64,1) = _
    rw [slot]; rfl
  have markerStoreGrant := caller_byte_write_grant entry markerStore rfl markerStoreAddress (slot_write_byte entry fit 104 (by decide))
  have bucketStoreAddress : (observed a (sitePC base bucketStore) (siteAt bucketStore)).write =
      some (dest + 105#64,1) := by
    change some ((a.regs.get? .x19).getD 0 + 105#64,1) = _
    rw [a19]; rfl
  have bucketStoreGrant := caller_byte_write_grant entry bucketStore rfl bucketStoreAddress (slot_write_byte entry fit 105 (by decide))
  have clockLoadAddress : (observed b (sitePC base clockLoad) (siteAt clockLoad)).read =
      some (scratchBase s + 24#64,8) := by
    change some ((b.regs.get? .x26).getD 0 + 24#64,8) = _
    rw [b26]; rfl
  have clockLoadGrant := caller_word_read_grant entry clockLoad clockLoadAddress rfl span (aligned_add (by decide) entry.scratchAligned (by decide))
  have addedStoreAddress : (observed d (sitePC base addedStore) (siteAt addedStore)).write =
      some (dest + 120#64,8) := by
    change some ((d.regs.get? .x19).getD 0 + 120#64,8) = _
    rw [d19]; rfl
  have addedStoreGrant := caller_word_write_grant entry addedStore rfl addedStoreAddress loan aligned
  have queriedStoreAddress : (observed e (sitePC base queriedStore) (siteAt queriedStore)).write =
      some (dest + 128#64,8) := by
    change some ((e.regs.get? .x19).getD 0 + 128#64,8) = _
    rw [e19]; rfl
  have queriedStoreGrant := caller_word_write_grant entry queriedStore rfl queriedStoreAddress loan' aligned'
  have safe := SafeReplay.next ⟨stack_at_depth entry (n := 144) (by decide) sp,frame⟩ markerStoreGrant.1
    (caller_running entry markerStore pc) first (SafeReplay.next ⟨stack_at_depth entry (n := 144) (by decide) a2,fa⟩ bucketStoreGrant.1
    (caller_running entry bucketStore pa) second (SafeReplay.next ⟨stack_at_depth entry (n := 144) (by decide) b2,fb⟩ clockLoadGrant.1
    (caller_running entry clockLoad pb) third (SafeReplay.next ⟨stack_at_depth entry (n := 144) (by decide) d2,fd⟩ addedStoreGrant.1
    (caller_running entry addedStore pd) fourth (SafeReplay.next ⟨stack_at_depth entry (n := 144) (by decide) e2,fe⟩ queriedStoreGrant.1
    (caller_running entry queriedStore pe) fifth (.done ⟨stack_at_depth entry (n := 144) (by decide) u2,post⟩)))))
  have peers := PeerReplay.next first (root_peer_step entry frame markerStore pc markerStoreGrant.1 markerStoreGrant.2 first)
    (PeerReplay.next second (root_peer_step entry fa bucketStore pa bucketStoreGrant.1 bucketStoreGrant.2 second)
    (PeerReplay.next third (root_peer_step entry fb clockLoad pb clockLoadGrant.1 clockLoadGrant.2 third)
    (PeerReplay.next fourth (root_peer_step entry fd addedStore pd addedStoreGrant.1 addedStoreGrant.2 fourth)
    (PeerReplay.next fifth (root_peer_step entry fe queriedStore pe queriedStoreGrant.1 queriedStoreGrant.2 fifth)
    (.done _)))))
  refine ⟨⟨_,⟨safe,peers⟩,rfl,?_⟩,post,?_,?_,?_⟩
  · simp only [installMetadataTrace,observed]
    have write1 : effectiveAddress t (siteAt markerStore) = dest + 104#64 := by
      change (t.regs.get? .x19).getD 0 + 104#64 = _
      rw [slot]; rfl
    have write2 : effectiveAddress a (siteAt bucketStore) = dest + 105#64 := by
      change (a.regs.get? .x19).getD 0 + 105#64 = _
      rw [a19]; rfl
    have read : effectiveAddress b (siteAt clockLoad) = scratchBase s + 24#64 := by
      change (b.regs.get? .x26).getD 0 + 24#64 = _
      rw [b26]; rfl
    have write3 : effectiveAddress d (siteAt addedStore) = dest + 120#64 := by
      change (d.regs.get? .x19).getD 0 + 120#64 = _
      rw [d19]; rfl
    have write4 : effectiveAddress e (siteAt queriedStore) = dest + 128#64 := by
      change (e.regs.get? .x19).getD 0 + 128#64 = _
      rw [e19]; rfl
    rw [write1,write2,read,write3,write4] <;> rfl
  · refine (read_put _ _ _).trans (congrArg some ?_)
    change base + 224#64 + 4#64 = base + 228#64
    rw [BitVec.add_assoc]; rfl
  · exact (wordKept e queriedStore _ _ .x5 (by decide) (by decide)).trans e5
  · intro r fixed
    have okay : r ≠ .PC ∧ r ≠ .nextPC ∧ r ≠ .x5 := by
      rcases fixed with rfl | rfl | rfl | rfl | rfl <;> decide
    exact (wordKept e queriedStore _ _ r okay.1 okay.2.1).trans
      ((wordKept d addedStore _ _ r okay.1 okay.2.1).trans
        ((register_other base clockLoad b (.Regidx 5) (now p s) r okay.1 okay.2.1 okay.2.2).trans (byteKept r okay.1 okay.2.1)))

end Discv5.NodeAdd.RISCV64
