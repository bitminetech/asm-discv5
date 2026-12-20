import ImportedProofs.Secp256k1Sign.LocalDataARM64
import ImportedProofs.Secp256k1Sign.CopyObservationARM64

namespace Discv5.IDSign.ARM64
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000
open Discv5.IDVerify.ARM64 (FetchedTrace BoundedTrace copied_octets octets_congr)


open Arm64
open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_aligned stackRegion_slice
  regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (decodedEvents frameMem writeWords_canRead writeWords_canWrite)
open Crypto.X25519.Mul.ARM64 (mov)
open AES128GHASH.RV64 (octets)
open Discv5.Copy.ARM64 (Within)

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000
attribute [local irreducible] runDecoded

theorem stackWindow {layout : LinkLayout} {s : State} (entry : CallerEntry layout s)
    (offset length : Nat) (fit : offset + length ≤ 288) :
    let window : Region := ⟨s.sp - 288#64 + BitVec.ofNat 64 offset, length⟩
    window.Valid ∧ (∀ p, window.Contains p → (stack s).Contains p) ∧
      (∀ p, window.Contains p → (localFrame s).Contains p) := by
  let r := stackRegion s.sp 288
  have stackEnough : 288 ≤ s.sp.toNat := Nat.le_trans (by decide) entry.stackSize
  have valid : r.Valid := stackRegion_valid _ _ stackEnough
  have sliced : r = regionSlice (stack s) 2032 288 :=
    (stackRegion_slice s.sp 2320 2032 288 (by decide +kernel)).symm
  have inside := regionSlice_inside r offset length valid fit
  exact ⟨regionSlice_valid r offset length valid fit, (fun p hp =>
    regionSlice_inside _ 2032 288 entry.stackGrant.toReadable.valid (by change 2032 + 288 ≤ 2320; decide)
      p (sliced ▸ inside p hp)), inside⟩

theorem copyCodeLoaded {layout : LinkLayout} {s : State} (entry : CallerEntry layout s)
    {m : Memory} (same : ∀ p, ¬ (stack s).Contains p → m.cells p = s.mem.cells p) :
    Discv5.Copy.ARM64.ImageLoaded (copyAddress s.pc) m := by
  intro i
  obtain ⟨aligned, exec, word⟩ := entry.copy i
  let p := copyAddress s.pc + BitVec.ofNat 64 (4 * i.val)
  have cells : CellsOnRange m s.mem p 4 := by
    intro j fit
    apply same
    intro inside
    apply entry.copySeparate _
    refine ⟨inside, ?_⟩
    have hit := caller_region_contains_offset (copyCode s) entry.copyValid (4 * i.val + j)
      (by change 4 * i.val + j < 48; have := i.isLt; omega)
    simpa only [p, copyCode, BitVec.ofNat_add, BitVec.add_assoc] using hit
  refine ⟨aligned, (canExec_cells_eq _ _ _ _ cells).trans exec, ?_⟩
  have sameWord := congrArg (fun data : BitVec 64 => data.setWidth 32)
    (readSized_cells_eq _ _ p .W32 false cells)
  have sameWord : m.read32 p = s.mem.read32 p := by
    simpa [Memory.readSized, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
      using sameWord
  exact sameWord.trans word

def domainCall (layout : LinkLayout) (s : State) : State :=
  Call.child layout s.pc .domain (runDecoded entryCode s)

private theorem domainTransfer (layout : LinkLayout) (base : BitVec 64) (u : State) :
    let v := Call.child layout base .domain u
    v.pc = copyAddress base ∧ v.sp = u.sp ∧ v.readReg64 .lr = u.pc + 4#64 ∧
      v.readReg64 .x0 = u.readReg64 .x0 ∧ v.readReg64 .x1 = u.readReg64 .x1 ∧
      Discv5.Copy.ARM64.size v = (u.readReg64 .x2).toNat ∧ v.mem = u.mem ∧
      v.status = u.status := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem CallerEntry.domainRegisters {layout : LinkLayout} {s : State} (entry : CallerEntry layout s) :
    let u := domainCall layout s
    u.pc = copyAddress s.pc ∧ u.sp = s.sp - 288#64 ∧ u.readReg64 .lr = s.pc + 0x44#64 ∧
      u.readReg64 .x0 = s.sp - 288#64 ∧ u.readReg64 .x1 = domainAddress s.pc ∧
      Discv5.Copy.ARM64.size u = 27 ∧ u.mem = frameMem s 96 ∧ u.status = .Running := by
  have opened := open_frame s entry.saveAccess
  obtain ⟨pc, sp, lr, dest, src, size, mem, status⟩ := domainTransfer layout s.pc (runDecoded entryCode s)
  refine ⟨pc, sp.trans opened.stack, ?_, dest.trans (opened.copyDestination.trans opened.stack),
    src.trans opened.copySource, size.trans (congrArg BitVec.toNat opened.copyLength), mem.trans opened.memory,
    status.trans (opened.live.trans entry.running)⟩
  unfold domainCall
  rw [lr, opened.pc, BitVec.add_assoc]
  rfl

private theorem domain_resume_decoded (layout : LinkLayout) :
    Crypto.Poly1305.ARM64.decodeAt (image layout) 0x44 = some (mov .x1 .x21) := by
  cases layout <;> decide +kernel

theorem resume_fetch {layout : LinkLayout} {base returnPC : BitVec 64} {m : Memory}
    {offset : Nat} {op : Instr}
    (index : (returnPC - base).toNat = offset)
    (checked : Crypto.Poly1305.ARM64.decodeAt (image layout) offset = some op)
    (loaded : (image layout base).CodeLoaded m) :
    (image layout base).fetchMem m returnPC = some op := by
  apply loaded_fetch_of_fetch loaded
  change ((image layout base).readWordOff (returnPC - base).toNat).bind decode = _
  rwa [index]

private theorem domainEntryFrom {layout : LinkLayout} {s child : State} (entry : CallerEntry layout s)
    (pc : child.pc = copyAddress s.pc) (sp : child.sp = s.sp - 288#64)
    (lr : child.readReg64 .lr = s.pc + 0x44#64)
    (dest : child.readReg64 .x0 = s.sp - 288#64) (source : child.readReg64 .x1 = domainAddress s.pc)
    (count : Discv5.Copy.ARM64.size child = 27) (mem : child.mem = frameMem s 96)
    (live : child.status = .Running) : Discv5.Copy.ARM64.Entry child := by
  have ⟨valid, inside, _⟩ := stackWindow entry 0 27 (by decide)
  have valid : (⟨s.sp - 288#64, 27⟩ : Region).Valid := by simpa only [BitVec.add_zero] using valid
  have owned (p : BitVec 64) (hit : (⟨s.sp - 288#64, 27⟩ : Region).Contains p) :
      (stack s).Contains p := inside p (by simpa only [BitVec.add_zero] using hit)
  have inside (p : BitVec 64) (hit : Within (s.sp - 288#64) 27 p) : (stack s).Contains p :=
    owned p (Discv5.Hash.ARM64.region_of_within ⟨s.sp - 288#64, 27⟩ valid hit)
  have stackAligned := stackRegion_aligned s.sp 288 entry.alignment (by decide)
    (Nat.le_trans (by decide : 288 ≤ 2320) entry.stackSize)
  have openedMem := (open_frame s entry.saveAccess).memory
  have wrapper : (image layout s.pc).CodeLoaded child.mem := by
    rw [mem, ← openedMem]
    exact entry.openedWrapper
  have index : (child.readReg64 .lr - s.pc).toNat = 0x44 := by
    rw [lr, address_delta]
    rfl
  have resume := resume_fetch index (domain_resume_decoded layout) wrapper
  have exec := fetchMem_some_canExec _ _ _ _ resume
  refine ⟨⟨⟨?_, live, ?_⟩, rfl, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, exec⟩
  · rw [pc]
    apply copyCodeLoaded entry
    intro p hp
    rw [mem, ← openedMem]
    exact entry.openedOutside hp
  · change ¬ Within child.pc 48 (child.readReg64 .lr)
    rw [pc, lr]
    rintro ⟨i, fit, hit⟩
    have dist := congrArg (fun p => p - copyAddress s.pc) hit
    have delta : s.pc + 0x44#64 - copyAddress s.pc = 0x12b4#64 := by
      unfold copyAddress
      change s.pc + 68#64 - (s.pc - 4720#64) = 4788#64
      bv_omega
    change s.pc + 0x44#64 - copyAddress s.pc =
      copyAddress s.pc + BitVec.ofNat 64 i - copyAddress s.pc at dist
    rw [delta, address_delta] at dist
    have numeric := congrArg BitVec.toNat dist
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)] at numeric
    change 4788 = i at numeric
    omega
  · change child.mem.canWrite (child.readReg64 .x0) (Discv5.Copy.ARM64.size child) = true
    rw [mem, dest, count, frameMem, writeWords_canWrite]
    have grant := caller_region_write s.mem ⟨s.sp - 288#64, 27⟩ valid
      (fun p hp => entry.stackGrant.writes p (owned p hp))
      0 27 (by change 0 + 27 ≤ 27; decide)
    simpa only [BitVec.add_zero] using grant
  · change child.mem.canRead (child.readReg64 .x1) (Discv5.Copy.ARM64.size child) = true
    rw [mem, source, count, frameMem]
    apply writeWords_canRead
    have grant := caller_region_read s.mem (domain s) entry.domainGrant.valid entry.domainGrant.bytes
      0 27 (by change 0 + 27 ≤ 27; decide)
    simpa only [domain, BitVec.add_zero] using grant
  · intro p code destination
    rw [pc] at code
    rw [dest, count] at destination
    exact entry.copySeparate p ⟨inside p destination,
      Discv5.Hash.ARM64.region_of_within (copyCode s) entry.copyValid code⟩
  · intro p src destination
    rw [source, count] at src
    rw [dest, count] at destination
    exact entry.domainSeparate p ⟨inside p destination,
      Discv5.Hash.ARM64.region_of_within (domain s) entry.domainGrant.valid src⟩
  · rw [pc]
    exact entry.copyValid
  · change (⟨child.readReg64 .x1, Discv5.Copy.ARM64.size child⟩ : Region).Valid
    rw [source, count]
    exact entry.domainGrant.valid
  · change (⟨child.readReg64 .x0, Discv5.Copy.ARM64.size child⟩ : Region).Valid
    rw [dest, count]
    exact valid
  · rw [sp]
    exact stackAligned
  · change (child.readReg64 .lr).toNat % 4 = 0
    unfold Program.fetchMem at resume
    split at resume
    · contradiction
    · split at resume
      · contradiction
      · rename_i aligned
        exact Classical.not_not.mp aligned

theorem CallerEntry.domainEntry {layout : LinkLayout} {s : State} (entry : CallerEntry layout s) :
    Discv5.Copy.ARM64.Entry (domainCall layout s) := by
  obtain ⟨pc, sp, lr, dest, source, count, mem, live⟩ := entry.domainRegisters
  exact domainEntryFrom entry pc sp lr dest source count mem live

def domainTrace (layout : LinkLayout) (s : State) (events : List Discv5.Copy.ARM64.Observation) :
    List InstructionObservation :=
  decodedEvents entryCode s ++ [instructionObservation (Call.domain.instruction layout) (runDecoded entryCode s)] ++
    CopyObservation.physical (s.sp - 288#64) (s.pc + 0x44#64) events

theorem CallerEntry.domainRun {layout : LinkLayout} {s : State} (entry : CallerEntry layout s) :
    ∃ (t : State) (events : List Discv5.Copy.ARM64.Observation),
      Discv5.Copy.ARM64.Completed (domainCall layout s) t events ∧
      BoundedTrace (program s.pc layout) s t (17 + 5 * 27 + 4) (prefixScope layout s) ∧
      t.pc = s.pc + 0x44#64 ∧ t.sp = s.sp - 288#64 ∧
      t.readReg64 .x0 = s.sp - 288#64 + 27#64 ∧
      octets t.mem (s.sp - 288#64) 27 = "discovery v5 identity proof".toUTF8.data.toList ∧
      FetchedTrace (program s.pc layout) s (domainTrace layout s events) t := by
  let child := domainCall layout s
  have admitted := entry.domainEntry
  obtain ⟨t, events, done, _, _, countBound, _⟩ :=
    _root_.ARM64.discv5_copy.equal.termination child admitted
  obtain ⟨childPC, sp, lr, dest, source, count, mem, _⟩ := entry.domainRegisters
  have starts := open_frame s entry.saveAccess
  have branchFetch : ∀ j < 4,
      (prefixScope layout s).protected ((runDecoded entryCode s).pc + BitVec.ofNat 64 j) := by
    rw [starts.pc]
    exact entry.wrapperFetch 0x40 (by decide)
  have step := call_bound (scope := prefixScope layout s) .domain starts.pc entry.openedWrapper
    (starts.live.trans entry.running) branchFetch
  have bytesBound : events.length ≤ 5 * 27 + 4 := by rw [count] at countBound; exact countBound
  have copyGrant (p : BitVec 64) (h : (⟨child.pc, 48⟩ : Region).Contains p) :
      (prefixScope layout s).protected p := by
    rw [childPC] at h
    exact .inl (.inr (.inl h))
  have sourceGrant (p : BitVec 64)
      (h : (⟨Discv5.Copy.ARM64.source child, Discv5.Copy.ARM64.size child⟩ : Region).Contains p) :
      (prefixScope layout s).protected p := by
    unfold Discv5.Copy.ARM64.source at h
    rw [source, count] at h
    exact .inl (.inr (.inr (.inr (.inr (.inr (.inl h))))))
  have destGrant (p : BitVec 64)
      (h : (⟨Discv5.Copy.ARM64.destination child, Discv5.Copy.ARM64.size child⟩ : Region).Contains p) :
      (prefixScope layout s).exclusive p := by
    unfold Discv5.Copy.ARM64.destination at h
    rw [dest, count] at h
    obtain ⟨_, inside, _⟩ := stackWindow entry 0 27 (by decide)
    exact .inl (inside p (by simpa only [BitVec.add_zero] using h))
  have steps := (entry.entryNative.append step).append
    (copy_bound (base := s.pc) (layout := layout) admitted done bytesBound copyGrant sourceGrant destGrant)
  have abi := _root_.ARM64.discv5_copy.equal.abi child t events admitted done
  have ref := _root_.ARM64.discv5_copy.equal.reference child t events admitted done
  have stackPointer := congrArg State.sp abi.2
  change t.sp = child.sp at stackPointer
  have output := ref.1
  change t.readReg64 .x0 = child.readReg64 .x0 + BitVec.ofNat 64 (Discv5.Copy.ARM64.size child) at output
  rw [dest, count] at output
  have copied := copied_octets admitted done
  change octets t.mem (child.readReg64 .x0) (Discv5.Copy.ARM64.size child) =
    octets child.mem (child.readReg64 .x1) (Discv5.Copy.ARM64.size child) at copied
  rw [dest, source, count] at copied
  have enter := fragment_trace (entry_decoded layout) (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl,
    BitVec.add_zero]) entry.wrapper (starts.live.trans entry.running)
  have jump := call_trace (layout := layout) .domain starts.pc entry.openedWrapper
    (starts.live.trans entry.running)
  have observed := CopyObservation.replay (base := s.pc) (layout := layout) done.1
    (_root_.ARM64.discv5_copy.equal.effects _ _ _ admitted done).2
  have completePC := abi.1.trans lr
  rw [sp, completePC] at observed
  have physical : FetchedTrace (program s.pc layout) s (domainTrace layout s events) t := by
    simpa only [domainTrace, List.append_assoc] using (enter.append jump).append observed
  refine ⟨t, events, done, steps, completePC, stackPointer.trans sp, output, copied.trans ?_, physical⟩
  rw [mem]
  change octets (frameMem s 96) (domain s).base 27 = _
  apply Eq.trans _ entry.domainBytes
  apply octets_congr
  intro i hi
  apply entry.frameOutside
  intro onSaved
  exact entry.domainSeparate _ ⟨saved_inside entry _ onSaved,
    caller_region_contains_offset (domain s) entry.domainGrant.valid i hi⟩

end Discv5.IDSign.ARM64
