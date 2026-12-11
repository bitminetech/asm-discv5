import Proofs.Discv5NodeAddRISCV64RootPeer
import Proofs.Discv5NodeAddRISCV64CopyTransfer

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.RISCV64.LinkedFetch (offset_in_region)
open Discv5.SetEndpoint.RISCV64 (aligned_add mappedBytes_congr_at)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

private def sequenceLoad : SiteIndex := ⟨101,by decide⟩
private def sequenceSave : SiteIndex := ⟨102,by decide⟩
private def lengthLoad : SiteIndex := ⟨103,by decide⟩
private def lengthSave : SiteIndex := ⟨104,by decide⟩
private def payloadOffsetSite : SiteIndex := ⟨105,by decide⟩
private def payloadSourceSite : SiteIndex := ⟨106,by decide⟩
private def payloadDestSite : SiteIndex := ⟨107,by decide⟩
private def payloadCallSite : SiteIndex := ⟨108,by decide⟩

theorem read_input_word {p : Placement} {s t : Machine} {base : Address} {r : Region}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (region : r ∈ [scratch s,enrInput s,recordHeader s,recordPayload p s])
    (valid : r.Valid) (off : Nat) (fit : off + 8 ≤ r.size) :
    SpanOf (Readable p s) (r.base + BitVec.ofNat 64 off) 8 ∧
    mappedBytes (view p t) (r.base + BitVec.ofNat 64 off) 8 =
      mappedBytes (view p s) (r.base + BitVec.ofNat 64 off) 8 := by
  have member : r ∈ readRegions p s := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at region
    rcases region with rfl | rfl | rfl | rfl <;> simp [readRegions]
  have bytes (i : Nat) (inside : i < 8) : r.Contains (r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact offset_in_region valid (show off + i < r.size by omega)
  exact ⟨fun i inside => ⟨r,member,bytes i inside⟩,
    mappedBytes_congr_at _ _ (fun i inside => input_unchanged entry frame region (bytes i inside))⟩

theorem slot_write_word {p : Placement} {s : Machine} {base : Address} {i : Nat}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (fit : i < 442)
    (off : Nat) (ends : off + 8 ≤ 448) (multiple : off % 8 = 0) :
    let slot := slotAddress (tableView p s) i
    SpanOf (Writable p s) (slot + BitVec.ofNat 64 off) 8 ∧
      (slot + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  obtain ⟨valid,align,_,loan⟩ := slot_region entry fit
  constructor
  · intro j width
    refine ⟨tableLoan p s,by simp [writeRegions],loan _ ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact offset_in_region valid (show off + j < 448 by omega)
  · change (slotAddress (tableView p s) i).toNat % 8 = 0 at align
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega

theorem slot_write_byte {p : Placement} {s : Machine} {base : Address} {i : Nat}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (fit : i < 442)
    (off : Nat) (ends : off < 448) :
    Writable p s (slotAddress (tableView p s) i + BitVec.ofNat 64 off) := by
  obtain ⟨valid,_,_,loan⟩ := slot_region entry fit
  exact ⟨tableLoan p s,by simp [writeRegions],loan _ (offset_in_region valid ends)⟩

def sequenceStoreTrace (base src dst : Address) : List Discv5.Bucket.RISCV64.Access :=
  [Discv5.Bucket.RISCV64.observe (sitePC base sequenceLoad) (siteAt sequenceLoad) (src + 72#64),
    Discv5.Bucket.RISCV64.observe (sitePC base sequenceSave) (siteAt sequenceSave) (dst + 112#64)]

def recordLengthStoreTrace (base src dst : Address) : List Discv5.Bucket.RISCV64.Access :=
  [Discv5.Bucket.RISCV64.observe (sitePC base lengthLoad) (siteAt lengthLoad) (src + 16#64),
    Discv5.Bucket.RISCV64.observe (sitePC base lengthSave) (siteAt lengthSave) (dst + 136#64)]

def payloadPrepareTrace (base source : Address) : List Discv5.Bucket.RISCV64.Access :=
  Discv5.Bucket.RISCV64.observe (sitePC base payloadOffsetSite) (siteAt payloadOffsetSite) (source + 8#64) ::
    [payloadSourceSite,payloadDestSite,payloadCallSite].map (quietEvent base)

theorem sequence_store {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t) (fit : i < 442)
    (sp : t.regs.get? .x2 = some (localStack s).base)
    (pc : t.regs.get? .PC = some (resumePC base 286))
    (slot : t.regs.get? .x19 = some (slotAddress (tableView p s) i))
    (enrReg : t.regs.get? .x9 = some (enrBase s)) :
    let seq := BitVec.ofNat 64 enr.seq.toNat
    let a := registerStep base sequenceLoad t (.Regidx 5) seq
    let u := storedWord p base sequenceSave a (slotAddress (tableView p s) i + 112#64) seq
    (∃ trace, (SafeReplay p s base t trace u ∧ PeerReplay p s base t trace u) ∧ trace.length = 2 ∧ trace = sequenceStoreTrace base (enrBase s) (slotAddress (tableView p s) i)) ∧ Frame p s u ∧
      u.regs.get? .PC = some (base + 298#64) ∧
      (∀ r, r = .x2 ∨ r = .x18 ∨ r = .x19 → u.regs.get? r = t.regs.get? r) := by
  let seq := BitVec.ofNat 64 enr.seq.toNat
  let a := registerStep base sequenceLoad t (.Regidx 5) seq
  let u := storedWord p base sequenceSave a (slotAddress (tableView p s) i + 112#64) seq
  have fa : Frame p s a := register_frame frame _ _ (by decide)
  have next : a.regs.get? .PC = some (sitePC base sequenceSave) :=
    (register_pc _ _ _ _ _).trans (congrArg some (following base _ _ (by decide)))
  obtain ⟨span,same⟩ := read_input_word entry frame (r := enrInput s) (by simp)
    (entry.readValid (enrInput s) (by simp [readRegions])) 72 (by change 80 ≤ 128; decide)
  change mappedBytes (view p t) (enrBase s + 72#64) 8 = mappedBytes (view p s) (enrBase s + 72#64) 8 at same
  rw [entry.sequence] at same
  have first := load_dword entry frame sequenceLoad pc (.Regidx 9) (.Regidx 5) 72 _ rfl enrReg span
    (aligned_add (by decide) entry.enrAligned (by decide))
  change NativeStep base t _ (registerStep base sequenceLoad t (.Regidx 5)
    (mappedBytes (view p t) (enrBase s + 72#64) 8)) at first
  rw [same] at first
  have putWord : a.regs.get? .x5 = some seq := by
    change (put (put (put t .nextPC _) .x5 _) .PC _).regs.get? .x5 = _
    rw [read_put_other _ _ _ _ (by decide),read_put]
  have aSlot : a.regs.get? .x19 = some (slotAddress (tableView p s) i) :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans slot
  obtain ⟨write,aligned⟩ := slot_write_word entry fit 112 (by decide) (by decide)
  obtain ⟨second,post⟩ := store_dword entry fa sequenceSave next (.Regidx 5) (.Regidx 19) 112 _ seq rfl
    aSlot putWord write aligned
  have spA : a.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans sp
  have spU : u.regs.get? .x2 = some (localStack s).base := by
    unfold u storedWord
    rw [read_put_other _ _ _ _ (by decide),Discv5.Bucket.RISCV64.word_regs,read_put_other _ _ _ _ (by decide)]
    exact spA
  have readAddr : (observed t (sitePC base sequenceLoad) (siteAt sequenceLoad)).read =
      some (enrBase s + 72#64,8) := by
    change some ((t.regs.get? .x9).getD 0 + 72#64,8) = _
    rw [enrReg]; rfl
  have writeAddr : (observed a (sitePC base sequenceSave) (siteAt sequenceSave)).write =
      some (slotAddress (tableView p s) i + 112#64,8) := by
    change some ((a.regs.get? .x19).getD 0 + 112#64,8) = _
    rw [aSlot]; rfl
  have readGrant := caller_word_read_grant entry sequenceLoad readAddr rfl span
    (aligned_add (by decide) entry.enrAligned (by decide))
  have writeGrant := caller_word_write_grant entry sequenceSave rfl writeAddr write aligned
  have safe := SafeReplay.next ⟨stack_at_depth entry (n := 144) (by decide) sp,frame⟩ readGrant.1
    (caller_running entry sequenceLoad pc) first
    (.next ⟨stack_at_depth entry (n := 144) (by decide) spA,fa⟩ writeGrant.1
      (caller_running entry sequenceSave next) second
      (.done ⟨stack_at_depth entry (n := 144) (by decide) spU,post⟩))
  have peers := PeerReplay.next first (root_peer_step entry frame sequenceLoad pc readGrant.1 readGrant.2 first)
    (.next second (root_peer_step entry fa sequenceSave next writeGrant.1 writeGrant.2 second) (.done _))
  refine ⟨⟨_,⟨safe,peers⟩,rfl,?_⟩,post,?_,?_⟩
  · simp only [sequenceStoreTrace, observed]
    have firstAddr : effectiveAddress t (siteAt sequenceLoad) = enrBase s + 72#64 := by
      change (t.regs.get? .x9).getD 0 + 72#64 = _
      rw [enrReg]; rfl
    have lastAddr : effectiveAddress a (siteAt sequenceSave) = slotAddress (tableView p s) i + 112#64 := by
      change (a.regs.get? .x19).getD 0 + 112#64 = _
      rw [(register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans slot]
      rfl
    rw [firstAddr,lastAddr]

  · refine (read_put _ _ _).trans (congrArg some ?_)
    change base + 294#64 + 4#64 = base + 298#64
    rw [BitVec.add_assoc]; rfl
  · intro r fixed
    rcases fixed with rfl | rfl | rfl <;>
      unfold storedWord <;>
      rw [read_put_other _ _ _ _ (by decide),Discv5.Bucket.RISCV64.word_regs,read_put_other _ _ _ _ (by decide),
        register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem record_length_store {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t) (fit : i < 442)
    (sp : t.regs.get? .x2 = some (localStack s).base)
    (pc : t.regs.get? .PC = some (base + 298#64))
    (slot : t.regs.get? .x19 = some (slotAddress (tableView p s) i))
    (inputReg : t.regs.get? .x18 = some (recordBase s)) :
    let len := BitVec.ofNat 64 (recordLength p s)
    let a := registerStep base lengthLoad t (.Regidx 12) len
    let u := storedWord p base lengthSave a (slotAddress (tableView p s) i + 136#64) len
    (∃ trace, (SafeReplay p s base t trace u ∧ PeerReplay p s base t trace u) ∧ trace.length = 2 ∧ trace = recordLengthStoreTrace base (recordBase s) (slotAddress (tableView p s) i)) ∧ Frame p s u ∧
      u.regs.get? .PC = some (base + 306#64) ∧ u.regs.get? .x12 = some len ∧
      (∀ r, r = .x2 ∨ r = .x18 ∨ r = .x19 → u.regs.get? r = t.regs.get? r) := by
  let len := BitVec.ofNat 64 (recordLength p s)
  let a := registerStep base lengthLoad t (.Regidx 12) len
  let u := storedWord p base lengthSave a (slotAddress (tableView p s) i + 136#64) len
  have fa : Frame p s a := register_frame frame _ _ (by decide)
  have next : a.regs.get? .PC = some (sitePC base lengthSave) :=
    (register_pc _ _ _ _ _).trans (congrArg some (following base _ _ (by decide)))
  obtain ⟨span,same⟩ := read_input_word entry frame (r := recordHeader s) (by simp)
    (entry.readValid (recordHeader s) (by simp [readRegions])) 16 (by change 24 ≤ 24; decide)
  have expected : mappedBytes (view p s) (recordBase s + 16#64) 8 = len := by
    unfold len recordLength
    rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
  change mappedBytes (view p t) (recordBase s + 16#64) 8 = mappedBytes (view p s) (recordBase s + 16#64) 8 at same
  have first := load_dword entry frame lengthLoad pc (.Regidx 18) (.Regidx 12) 16 _ rfl inputReg span
    (aligned_add (by decide) entry.recordAligned (by decide))
  change NativeStep base t _ (registerStep base lengthLoad t (.Regidx 12)
    (mappedBytes (view p t) (recordBase s + 16#64) 8)) at first
  rw [same,expected] at first
  have putWord : a.regs.get? .x12 = some len := by
    change (put (put (put t .nextPC _) .x12 _) .PC _).regs.get? .x12 = _
    rw [read_put_other _ _ _ _ (by decide),read_put]
  have aSlot : a.regs.get? .x19 = some (slotAddress (tableView p s) i) :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans slot
  obtain ⟨write,aligned⟩ := slot_write_word entry fit 136 (by decide) (by decide)
  obtain ⟨second,post⟩ := store_dword entry fa lengthSave next (.Regidx 12) (.Regidx 19) 136 _ len rfl
    aSlot putWord write aligned
  have spA : a.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans sp
  have spU : u.regs.get? .x2 = some (localStack s).base := by
    unfold u storedWord
    rw [read_put_other _ _ _ _ (by decide),Discv5.Bucket.RISCV64.word_regs,read_put_other _ _ _ _ (by decide)]
    exact spA
  have readAddr : (observed t (sitePC base lengthLoad) (siteAt lengthLoad)).read =
      some (recordBase s + 16#64,8) := by
    change some ((t.regs.get? .x18).getD 0 + 16#64,8) = _
    rw [inputReg]; rfl
  have writeAddr : (observed a (sitePC base lengthSave) (siteAt lengthSave)).write =
      some (slotAddress (tableView p s) i + 136#64,8) := by
    change some ((a.regs.get? .x19).getD 0 + 136#64,8) = _
    rw [aSlot]; rfl
  have readGrant := caller_word_read_grant entry lengthLoad readAddr rfl span
    (aligned_add (by decide) entry.recordAligned (by decide))
  have writeGrant := caller_word_write_grant entry lengthSave rfl writeAddr write aligned
  have safe := SafeReplay.next ⟨stack_at_depth entry (n := 144) (by decide) sp,frame⟩ readGrant.1
    (caller_running entry lengthLoad pc) first
    (.next ⟨stack_at_depth entry (n := 144) (by decide) spA,fa⟩ writeGrant.1
      (caller_running entry lengthSave next) second
      (.done ⟨stack_at_depth entry (n := 144) (by decide) spU,post⟩))
  have peers := PeerReplay.next first (root_peer_step entry frame lengthLoad pc readGrant.1 readGrant.2 first)
    (.next second (root_peer_step entry fa lengthSave next writeGrant.1 writeGrant.2 second) (.done _))
  refine ⟨⟨_,⟨safe,peers⟩,rfl,?_⟩,post,?_,?_,?_⟩
  · simp only [recordLengthStoreTrace, observed]
    have firstAddr : effectiveAddress t (siteAt lengthLoad) = recordBase s + 16#64 := by
      change (t.regs.get? .x18).getD 0 + 16#64 = _
      rw [inputReg]; rfl
    have lastAddr : effectiveAddress a (siteAt lengthSave) = slotAddress (tableView p s) i + 136#64 := by
      change (a.regs.get? .x19).getD 0 + 136#64 = _
      rw [(register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans slot]
      rfl
    rw [firstAddr,lastAddr]

  · refine (read_put _ _ _).trans (congrArg some ?_)
    change base + 302#64 + 4#64 = base + 306#64
    rw [BitVec.add_assoc]; rfl
  · unfold storedWord
    rw [read_put_other _ _ _ _ (by decide),Discv5.Bucket.RISCV64.word_regs,read_put_other _ _ _ _ (by decide)]
    exact putWord
  · intro r fixed
    rcases fixed with rfl | rfl | rfl <;>
      unfold storedWord <;>
      rw [read_put_other _ _ _ _ (by decide),Discv5.Bucket.RISCV64.word_regs,read_put_other _ _ _ _ (by decide),
        register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem payload_prepared {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (sp : t.regs.get? .x2 = some (localStack s).base)
    (pc : t.regs.get? .PC = some (base + 306#64))
    (slot : t.regs.get? .x19 = some (slotAddress (tableView p s) i))
    (inputReg : t.regs.get? .x18 = some (recordBase s))
    (len : t.regs.get? .x12 = some (BitVec.ofNat 64 (recordLength p s))) :
    ∃ u trace, Replay base (continuation s) t trace u ∧ trace.length = 4 ∧ Frame p s u ∧
      u.regs.get? .PC = some (childPC base .copy) ∧ u.regs.get? .x1 = some (resumePC base 318) ∧
      u.regs.get? .x10 = some (slotAddress (tableView p s) i + 144#64) ∧
      u.regs.get? .x11 = some (payloadBase p s) ∧ u.regs.get? .x12 = some (BitVec.ofNat 64 (recordLength p s)) ∧
      u.mem = t.mem ∧
      (∀ r, r = .x2 ∨ r = .x19 → u.regs.get? r = t.regs.get? r) ∧
      (SafeReplay p s base t trace u ∧ PeerReplay p s base t trace u) ∧ trace = payloadPrepareTrace base (recordBase s) := by
  let dest := slotAddress (tableView p s) i
  let a := registerStep base payloadOffsetSite t (.Regidx 5) (payloadOffset p s)
  let b := registerStep base payloadSourceSite a (.Regidx 11) (payloadBase p s)
  let d := registerStep base payloadDestSite b (.Regidx 10) (dest + 144#64)
  have fa : Frame p s a := register_frame frame _ _ (by decide)
  have fb : Frame p s b := register_frame fa _ _ (by decide)
  have fd : Frame p s d := register_frame fb _ _ (by decide)
  have pa : a.regs.get? .PC = some (sitePC base payloadSourceSite) :=
    (register_pc _ _ _ _ _).trans (congrArg some (following base _ _ (by decide)))
  have pb : b.regs.get? .PC = some (sitePC base payloadDestSite) :=
    (register_pc _ _ _ _ _).trans (congrArg some (following base _ _ (by decide)))
  have pd : d.regs.get? .PC = some (sitePC base payloadCallSite) :=
    (register_pc _ _ _ _ _).trans (congrArg some (following base _ _ (by decide)))
  obtain ⟨span,same⟩ := read_input_word entry frame (r := recordHeader s) (by simp)
    (entry.readValid (recordHeader s) (by simp [readRegions])) 8 (by change 16 ≤ 24; decide)
  have eqOff : mappedBytes (view p t) (recordBase s + 8#64) 8 = payloadOffset p s := same
  have first := load_dword entry frame payloadOffsetSite pc (.Regidx 18) (.Regidx 5) 8 _ rfl inputReg span
    (aligned_add (by decide) entry.recordAligned (by decide))
  change NativeStep base t _ (registerStep base payloadOffsetSite t (.Regidx 5)
    (mappedBytes (view p t) (recordBase s + 8#64) 8)) at first
  rw [eqOff] at first
  have a18 : a.regs.get? .x18 = some (recordBase s) :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans inputReg
  have a5 : a.regs.get? .x5 = some (payloadOffset p s) := by
    change (put (put (put t .nextPC _) .x5 _) .PC _).regs.get? .x5 = _
    rw [read_put_other _ _ _ _ (by decide),read_put]
  have second := add_registers entry fa payloadSourceSite pa (.Regidx 5) (.Regidx 18) (.Regidx 11)
    (recordBase s) (payloadOffset p s) rfl a18 a5
  have b19 : b.regs.get? .x19 = some dest := by
    unfold b a
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact slot
  have third := add_register_immediate entry fb payloadDestSite pb (.Regidx 19) (.Regidx 10) 144 dest rfl b19
  obtain ⟨call, post, loc, link, mem⟩ := invoke entry fd payloadCallSite pd .copy (-7982) rfl rfl rfl
  let u := entered base .copy 318 d
  have a2 : a.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans sp
  have b2 : b.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans a2
  have d2 : d.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans b2
  have u2 : u.regs.get? .x2 = some (localStack s).base := by
    unfold u entered
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    exact d2
  have readAddr : (observed t (sitePC base payloadOffsetSite) (siteAt payloadOffsetSite)).read =
      some (recordBase s + 8#64,8) := by
    change some ((t.regs.get? .x18).getD 0 + 8#64,8) = _
    rw [inputReg]; rfl
  have grant := caller_word_read_grant entry payloadOffsetSite readAddr rfl span
    (aligned_add (by decide) entry.recordAligned (by decide))
  have safe := SafeReplay.next ⟨stack_at_depth entry (n := 144) (by decide) sp,frame⟩ grant.1
    (caller_running entry payloadOffsetSite pc) first
    (SafeReplay.callerLocal entry payloadSourceSite fa a2 pa rfl rfl second
      (SafeReplay.callerLocal entry payloadDestSite fb b2 pb rfl rfl third
        (SafeReplay.callerLocal entry payloadCallSite fd d2 pd rfl rfl call
          (.done ⟨stack_at_depth entry (n := 144) (by decide) u2,post⟩))))
  have peers := PeerReplay.next first (root_peer_step entry frame payloadOffsetSite pc grant.1 grant.2 first)
    (PeerReplay.callerLocal entry payloadSourceSite fa pa rfl rfl second
      (PeerReplay.callerLocal entry payloadDestSite fb pb rfl rfl third
        (PeerReplay.callerLocal entry payloadCallSite fd pd rfl rfl call (.done _))))
  refine ⟨u,_,.next (caller_running entry payloadOffsetSite pc) first
    (.next (caller_running entry payloadSourceSite pa) second
      (.next (caller_running entry payloadDestSite pb) third
        (.next (caller_running entry payloadCallSite pd) call (.done _)))),rfl,post,loc,link,?_,?_,?_,?_,?_,⟨safe,peers⟩,?_⟩
  · unfold u entered d
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    rw [registerStep,read_put_other _ _ _ _ (by decide)]
    exact read_put _ _ _
  · unfold u entered d b
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [registerStep,read_put_other _ _ _ _ (by decide)]
    exact read_put _ _ _
  · unfold u entered d b a
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact len
  · exact mem.trans ((register_memory _ _ _ _ _).trans
      ((register_memory _ _ _ _ _).trans (register_memory _ _ _ _ _)))
  · intro r preserved
    rcases preserved with rfl | rfl <;>
      unfold u entered d b a <;>
      rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
        register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
        register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
        register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]

  · simp only [payloadPrepareTrace, observed]
    have source : effectiveAddress t (siteAt payloadOffsetSite) = recordBase s + 8#64 := by
      change (t.regs.get? .x18).getD 0 + 8#64 = _
      rw [inputReg]; rfl
    rw [source]
    rfl

end Discv5.NodeAdd.RISCV64
