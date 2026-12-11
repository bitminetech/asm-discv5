import ImportedProofs.Discv5SendWhoareyouARM64.MaskExit
import Proofs.Discv5ENREndpointARM64Memory

namespace Discv5.SendWhoareyou.ARM64

open Arm64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (InstructionObservation caller_region_contains_offset codeLoaded_iff)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.Poly1305.ARM64 (Replay)
open Discv5.Copy.ARM64 (Within readBytes destination source size continuation kept)
open Discv5.Reseed.ARM64 (codeLoaded_through_cells)

set_option maxRecDepth 8192

structure PacketMemory (initial current : State) : Prop where
  stable : ∀ p, ¬ (stack initial).Contains p → ¬ (scratch initial).Contains p → current.mem.cells p = initial.mem.cells p
  scratchPrefix : ∀ p, Within (initial.readReg64 .x0) 24 p → current.mem.cells p = initial.mem.cells p
  reads : ∀ p n, initial.mem.canRead p n = true → current.mem.canRead p n = true
  writes : ∀ p n, current.mem.canWrite p n = initial.mem.canWrite p n
  frame : ∀ p, Within (initial.sp - 96#64) 96 p → current.mem.cells p =
    (Crypto.HMACSHA256.ARM64.frameMem initial 96#64).cells p

theorem MaskExit.packet_memory {initial after : State} {challenge : Challenge} (done : MaskExit initial after challenge) :
    PacketMemory initial after := ⟨done.preserved, done.scratchPrefix, done.readable, done.writable, done.frame⟩

theorem PacketMemory.write_scratch {initial before after : State} (m : PacketMemory initial before)
    (stackLoan : StackLoan initial) (apart : (scratch initial).Disjoint (stack initial))
    (localFrame : ∀ p, ¬ (scratch initial).Contains p → after.mem.cells p = before.mem.cells p)
    (headFrame : ∀ p, Within (initial.readReg64 .x0) 24 p → after.mem.cells p = before.mem.cells p)
    (localRead : ∀ p n, before.mem.canRead p n = true → after.mem.canRead p n = true)
    (localWrite : ∀ p n, after.mem.canWrite p n = before.mem.canWrite p n) : PacketMemory initial after := by
  refine ⟨fun p hs hw => (localFrame p hw).trans (m.stable p hs hw),
    fun p hs => (headFrame p hs).trans (m.scratchPrefix p hs),
    fun p n h => localRead p n (m.reads p n h), fun p n => (localWrite p n).trans (m.writes p n), ?_⟩
  intro p h
  exact (localFrame p (fun hw => apart p ⟨hw, frame_inside _ stackLoan p h⟩)).trans (m.frame p h)

theorem PacketMemory.copy {initial s after : State} {events : List Discv5.Copy.ARM64.Observation}
    (m : PacketMemory initial s) (stackLoan : StackLoan initial) (apart : (scratch initial).Disjoint (stack initial))
    (entry : Discv5.Copy.ARM64.Entry s) (ran : Discv5.Copy.ARM64.Completed s after events)
    (dst : ∀ p, Within (destination s) (size s) p → (scratch initial).Contains p)
    (awayPrefix : ∀ p, Within (initial.readReg64 .x0) 24 p → ¬ Within (destination s) (size s) p) :
    PacketMemory initial after := by
  obtain ⟨_, frame, _⟩ := _root_.ARM64.discv5_copy.equal.memorySafety s after events entry ran
  have writes := copy_memory entry ran
  refine m.write_scratch stackLoan apart (fun p off => frame p (fun h => off (dst p h))) (fun p h => frame p (awayPrefix p h)) ?_ ?_
  · intro p n readable
    rw [writes]
    exact Discv5.Bucket.ARM64.write_bytes_preserves_read _ _ _ _ _ readable
  · intro p n
    rw [writes]
    exact Discv5.Copy.ARM64.writeBytes_allPerm _ _ _ _ _ _

theorem PacketMemory.code {initial s : State} {image : Program} (m : PacketMemory initial s)
    (loan : CodeLoan initial image) : image.CodeLoaded s.mem := by
  apply codeLoaded_through_cells loan.loaded
  intro i hi
  exact m.stable _ (loan.stackApart _ ⟨i, hi, rfl⟩) (loan.scratchApart _ ⟨i, hi, rfl⟩)

theorem PacketMemory.copy_code {initial s : State} {copy : Address} (m : PacketMemory initial s)
    (loan : CopyImageLoan copy initial) : Discv5.Copy.ARM64.ImageLoaded copy s.mem := by
  intro i
  obtain ⟨aligned, exec, word⟩ := loan.loaded i
  let pc := copy + BitVec.ofNat 64 (4 * i.val)
  have cells (j : Nat) (fits : j < 4) : s.mem.cells (pc + BitVec.ofNat 64 j) =
      initial.mem.cells (pc + BitVec.ofNat 64 j) := by
    have inImage := caller_region_contains_offset (⟨copy, 48⟩ : Region) loan.valid (4 * i.val + j)
      (by change 4 * i.val + j < 48; have := i.isLt; omega)
    have hit : (⟨copy, 48⟩ : Region).Contains (pc + BitVec.ofNat 64 j) := by
      simpa only [pc, BitVec.ofNat_add, BitVec.add_assoc] using inImage
    exact m.stable _ (fun hs => loan.stackApart _ ⟨hit, hs⟩) (fun hw => loan.scratchApart _ ⟨hit, hw⟩)
  exact ⟨aligned, (Crypto.ARM64.Imported.canExec_cells_eq _ _ _ _ cells).trans exec,
    (Discv5.ENREndpoint.ARM64.read32_same pc cells).trans word⟩

theorem PacketMemory.slot_stable {initial s : State} (m : PacketMemory initial s)
    (stackApart : (slot initial).Disjoint (stack initial)) (scratchApart : (slot initial).Disjoint (scratch initial))
    (p : Address) (visible : (slot initial).Contains p) : s.mem.cells p = initial.mem.cells p :=
  m.stable p (fun hs => stackApart p ⟨visible, hs⟩) (fun hw => scratchApart p ⟨visible, hw⟩)

theorem pointer_separate (ptr p : Address) (l lsize r rsize : Nat)
    (lvalid : l + lsize ≤ 2^64) (rvalid : r + rsize ≤ 2^64) (ordered : l + lsize ≤ r ∨ r + rsize ≤ l)
    (h : Within (ptr + BitVec.ofNat 64 l) lsize p) : ¬ Within (ptr + BitVec.ofNat 64 r) rsize p := by
  obtain ⟨i, hi, atLeft⟩ := h
  rintro ⟨j, hj, atRight⟩
  have he := atLeft.symm.trans atRight
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_right_inj] at he
  have nat := congrArg BitVec.toNat he
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show l + i < 2^64 by omega),
    Nat.mod_eq_of_lt (show r + j < 2^64 by omega)] at nat
  omega

theorem PacketMemory.iv_setup {s before : State} {challenge : Challenge}
    (run : MaskExit s before challenge) (stackLoan : StackLoan s) (scratchLoan : ScratchLoan s)
    (apart : (scratch s).Disjoint (stack s)) : PacketMemory s (ivPrepared before) := by
  apply run.packet_memory.write_scratch stackLoan apart
  · intro p outside
    have mem := (iv_args before 0).2.2.2.2.2.2.2.1
    change (ivPrepared before).mem = _ at mem
    rw [mem]
    apply listHeader_outside
    rw [run.scratchPtr, packetList]
    exact fun hit => outside (scratch_span s scratchLoan (offset := 6776) (by decide) p hit)
  · intro p prefixBytes
    have mem := (iv_args before 0).2.2.2.2.2.2.2.1
    change (ivPrepared before).mem = _ at mem
    rw [mem]
    apply listHeader_outside
    rw [run.scratchPtr, packetList]
    apply span_separate (s.readReg64 .x0) p 0 24 6776 24 (by decide) (by decide) (.inl (by decide))
    simpa only [BitVec.add_zero] using prefixBytes
  · intro p n h
    change (listHeader before.mem (packetList (before.readReg64 .x28)) 1304#64 63#64).canRead p n = true
    unfold listHeader
    exact Crypto.ARM64.Imported.canRead_write64 _ _ _ _ _ (Crypto.ARM64.Imported.canRead_write64 _ _ _ _ _
      (Crypto.ARM64.Imported.canRead_write64 _ _ _ _ _ h))
  · intro p n
    change (listHeader before.mem (packetList (before.readReg64 .x28)) 1304#64 63#64).canWrite p n = _
    exact listHeader_canWrite _ _ _ _ _ _

theorem CodeLoan.resume {initial s : State} {calls : CallWords} (m : PacketMemory initial s)
    (loan : CodeLoan initial (program calls initial.pc)) (i : Fin 57) (instruction : Instr)
    (decodes : decode ((words calls)[i.val]!) = some instruction) :
    let ret := initial.pc + BitVec.ofNat 64 (4 * i.val)
    ret.toNat % 4 = 0 ∧ s.mem.canExec ret 4 = true := by
  have atWord := fetch_at initial.pc calls i
  rw [decodes] at atWord
  have fetched := Crypto.ARM64.Imported.loaded_fetch_of_fetch (m.code loan) atWord
  refine ⟨?_, Crypto.ARM64.Imported.fetchMem_some_canExec _ _ _ _ fetched⟩
  unfold Program.fetchMem at fetched
  split at fetched
  · contradiction
  split at fetched
  · contradiction
  · rename_i h; exact Classical.not_not.mp h

theorem PacketMemory.iv_encoded {s after : State} {challenge : Challenge} (m : PacketMemory s after)
    (loan : ChallengeLoan s challenge) (slotStack : (slot s).Disjoint (stack s))
    (slotScratch : (slot s).Disjoint (scratch s)) :
    readBytes after.mem (s.readReg64 .x1 + 72#64) 16 = challenge.iv.toList.map UInt8.toBitVec := by
  have len : challenge.iv.toList.length = 16 := Vector.length_toList
  refine (congrArg (readBytes after.mem (s.readReg64 .x1 + 72#64)) len.symm).trans ?_
  apply readBytes_bitvec
  intro i hi
  have h16 : i < 16 := by rwa [len] at hi
  have eq := loan.iv ⟨i, h16⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at eq ⊢
  refine Eq.trans ?_ (by simpa only [Vector.getElem_toList] using eq)
  unfold Memory.read8
  rw [m.slot_stable slotStack slotScratch (s.readReg64 .x1 + BitVec.ofNat 64 (72 + i))
    (caller_region_contains_offset (slot s) loan.valid _ (by change 72 + i < 136; omega))]

end Discv5.SendWhoareyou.ARM64
