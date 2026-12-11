import ImportedProofs.Discv5SendWhoareyouARM64.PacketCopies

namespace Discv5.SendWhoareyou.ARM64

open Arm64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (stackRegion_valid stackRegion_slice regionSlice regionSlice_valid regionSlice_inside)
open Discv5.Copy.ARM64 (Within continuation)

set_option maxRecDepth 8192

abbrev actionBuffer (s : State) : Region := ⟨Discv5.Action.ARM64.buffer s, Discv5.Action.ARM64.capacity s⟩

def sendCode (target : Address) : List Region :=
  [⟨target, 136⟩, ⟨Discv5.SendPacket.ARM64.actionPC target, 140⟩,
    ⟨Discv5.Action.ARM64.childBase (Discv5.SendPacket.ARM64.actionPC target), 40⟩,
    ⟨Discv5.SendPacket.ARM64.copyPC target, 48⟩]

structure QueueLoan (s : State) (actual : Nat) : Prop where
  valid : (actionBuffer s).Valid
  capacity : Discv5.Action.ARM64.capacity s = actual
  usedFits : Discv5.Action.bufferHeader + Discv5.Action.ARM64.used s ≤ actual
  usedAligned : Discv5.Action.ARM64.used s % 8 = 0
  fieldAligned : (Discv5.Action.ARM64.scratchField s).toNat % 8 = 0
  bufferAligned : (Discv5.Action.ARM64.buffer s).toNat % 8 = 0
  countRead : s.mem.canRead (Discv5.Action.ARM64.countField s) 8 = true
  capacityRead : s.mem.canRead (Discv5.Action.ARM64.buffer s) 8 = true
  write : s.mem.canWrite (Discv5.Action.ARM64.buffer s) actual = true
  stackApart : (actionBuffer s).Disjoint (stack s)
  scratchApart : (actionBuffer s).Disjoint (scratch s)
  slotApart : (actionBuffer s).Disjoint (slot s)

structure QueueCode (s : State) (target : Address) : Prop where
  below : 6512 ≤ target.toNat
  send : Discv5.SendPacket.ARM64.ImageLoaded target s.mem
  action : Discv5.Action.ARM64.ImageLoaded (Discv5.SendPacket.ARM64.actionPC target) s.mem
  zero : Discv5.Zero.ARM64.ImageLoaded
    (Discv5.Action.ARM64.childBase (Discv5.SendPacket.ARM64.actionPC target)) s.mem
  copy : Discv5.Copy.ARM64.ImageLoaded (Discv5.SendPacket.ARM64.copyPC target) s.mem
  valid : ∀ r ∈ sendCode target, r.Valid
  stackApart : ∀ r ∈ sendCode target, r.Disjoint (stack s)
  scratchApart : ∀ r ∈ sendCode target, r.Disjoint (scratch s)
  bufferApart : ∀ r ∈ sendCode target, r.Disjoint (actionBuffer s)
  returnOutside : ∀ r ∈ sendCode target, ¬ r.Contains (s.pc + 200#64)
  returnOffBuffer : ∀ i < 4, ¬ (actionBuffer s).Contains (s.pc + 200#64 + BitVec.ofNat 64 i)

structure QueueArguments (s child : State) (target : Address) (challenge : Challenge) : Prop where
  targetPC : child.pc = target
  returnPC : child.readReg64 .lr = s.pc + 200#64
  sp : child.sp = s.sp - 96#64
  scratchPtr : child.readReg64 .x0 = s.readReg64 .x0
  endpointPtr : child.readReg64 .x1 = s.readReg64 .x1 + 32#64
  live : child.status = .Running
  packetCount : child.mem.read64 (packetList (s.readReg64 .x0) + 16#64) = 63#64
  packet : Discv5.Copy.ARM64.readBytes child.mem (packetList (s.readReg64 .x0) + 24#64) 63 =
    challenge.wireBytes.data.toList.map UInt8.toBitVec
  memory : PacketMemory s child

private theorem word_image {s child : State} (mem : PacketMemory s child) {r : Region} (valid : r.Valid)
    (offStack : r.Disjoint (stack s)) (offScratch : r.Disjoint (scratch s))
    (offset : Nat) (fit : offset + 4 ≤ r.bytes)
    (row : let p := r.base + BitVec.ofNat 64 offset
      p.toNat % 4 = 0 ∧ s.mem.canExec p 4 = true ∧ s.mem.read32 p = word) :
    let p := r.base + BitVec.ofNat 64 offset
    p.toNat % 4 = 0 ∧ child.mem.canExec p 4 = true ∧ child.mem.read32 p = word := by
  let p := r.base + BitVec.ofNat 64 offset
  have cells (i) (h : i < 4) : child.mem.cells (p + BitVec.ofNat 64 i) = s.mem.cells (p + BitVec.ofNat 64 i) := by
    have region := caller_region_contains_offset r valid (offset + i) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at region
    exact mem.stable _ (fun a => offStack _ ⟨region, a⟩) (fun a => offScratch _ ⟨region, a⟩)
  exact ⟨row.1, (Crypto.ARM64.Imported.canExec_cells_eq _ _ _ _ cells).trans row.2.1,
    (Discv5.ENREndpoint.ARM64.read32_same p cells).trans row.2.2⟩

private theorem copy_region (target : Address) : (⟨Discv5.SendPacket.ARM64.copyPC target, 48⟩ : Region) ∈ sendCode target := by
  simp [sendCode]

private theorem queueBuffer {s child : State} {target : Address} {challenge : Challenge}
    (a : QueueArguments s child target challenge) : Discv5.Action.ARM64.buffer child = Discv5.Action.ARM64.buffer s := by
  unfold Discv5.Action.ARM64.buffer Discv5.Action.ARM64.scratchField
  rw [a.scratchPtr]
  apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
  intro i
  apply a.memory.scratchPrefix
  refine ⟨16 + i.val, by have := i.isLt; omega, ?_⟩
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]

theorem queue_fields {s child : State} {target : Address} {actual : Nat} {challenge : Challenge}
    (a : QueueArguments s child target challenge) (queue : QueueLoan s actual) :
    Discv5.Action.ARM64.buffer child = Discv5.Action.ARM64.buffer s ∧
      Discv5.Action.ARM64.capacity child = Discv5.Action.ARM64.capacity s ∧
      Discv5.Action.ARM64.used child = Discv5.Action.ARM64.used s := by
  have sameBuffer := queueBuffer a
  have cell (off : Nat) (fits : off + 8 ≤ Discv5.Action.ARM64.capacity s) :
      child.mem.read64 ((actionBuffer s).base + BitVec.ofNat 64 off) =
        s.mem.read64 ((actionBuffer s).base + BitVec.ofNat 64 off) := by
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro i
    have present := caller_region_contains_offset (actionBuffer s) queue.valid (off + i.val) (by
      change off + i.val < Discv5.Action.ARM64.capacity s; have := i.isLt; omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at present
    exact a.memory.stable _ (fun hs => queue.stackApart _ ⟨present, hs⟩)
      (fun hw => queue.scratchApart _ ⟨present, hw⟩)
  have enough := queue.usedFits
  rw [← queue.capacity] at enough
  change 24 + Discv5.Action.ARM64.used s ≤ Discv5.Action.ARM64.capacity s at enough
  refine ⟨sameBuffer, ?_, ?_⟩
  · unfold Discv5.Action.ARM64.capacity
    rw [sameBuffer]
    have same := cell 0 (by omega)
    simpa only [BitVec.add_zero] using congrArg BitVec.toNat same
  · unfold Discv5.Action.ARM64.used Discv5.Action.ARM64.countField
    rw [sameBuffer]
    exact congrArg BitVec.toNat (cell 16 (by omega))

theorem queue_input {s child : State} {target : Address} {challenge : Challenge}
    (a : QueueArguments s child target challenge) (loan : ChallengeLoan s challenge)
    (slotStack : (slot s).Disjoint (stack s)) (slotScratch : (slot s).Disjoint (scratch s)) :
    Discv5.SendPacket.ARM64.Inputs child challenge.destination challenge.padding challenge.wireBytes := by
  apply enqueue_input child challenge loan.destination
  · intro i
    rw [a.endpointPtr]
    refine Eq.trans ?_ (loan.endpoint i)
    unfold Memory.read8
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hit := caller_region_contains_offset (slot s) loan.valid (32 + i.val) (by
      change 32 + i.val < 136; have := i.isLt; omega)
    rw [a.memory.slot_stable slotStack slotScratch (s.readReg64 .x1 + BitVec.ofNat 64 (32 + i.val)) hit]
  · rw [a.scratchPtr]; exact a.packetCount
  · rw [a.scratchPtr]; exact a.packet

private def fromLocal (r : Discv5.Baseline.Region) : Region := ⟨r.base, r.size⟩

private theorem code_membership {s child : State} {target : Address} {challenge : Challenge}
    (a : QueueArguments s child target challenge) (r : Discv5.Baseline.Region)
    (member : r ∈ Discv5.SendPacket.ARM64.imageRegions child) : fromLocal r ∈ sendCode target := by
  unfold Discv5.SendPacket.ARM64.imageRegions Discv5.SendPacket.ARM64.callerCode
    Discv5.SendPacket.ARM64.actionCode Discv5.SendPacket.ARM64.zeroCode
    Discv5.SendPacket.ARM64.copyCode at member
  rw [a.targetPC] at member
  have related := List.mem_map_of_mem (f := fromLocal) member
  exact related

private theorem queue_images {s child : State} {target : Address} {challenge : Challenge}
    (a : QueueArguments s child target challenge) (images : QueueCode s target) :
    Discv5.SendPacket.ARM64.ImageLoaded child.pc child.mem ∧
      Discv5.Action.ARM64.ImageLoaded (Discv5.SendPacket.ARM64.actionPC child.pc) child.mem ∧
      Discv5.Zero.ARM64.ImageLoaded (Discv5.Action.ARM64.childBase (Discv5.SendPacket.ARM64.actionPC child.pc)) child.mem ∧
      Discv5.Copy.ARM64.ImageLoaded (Discv5.SendPacket.ARM64.copyPC child.pc) child.mem := by
  rw [a.targetPC]
  have sendMember : (⟨target, 136⟩ : Region) ∈ sendCode target := by simp [sendCode]
  have actionMember : (⟨Discv5.SendPacket.ARM64.actionPC target, 140⟩ : Region) ∈ sendCode target := by simp [sendCode]
  have zeroMember : (⟨Discv5.Action.ARM64.childBase (Discv5.SendPacket.ARM64.actionPC target), 40⟩ : Region)
      ∈ sendCode target := by simp [sendCode]
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · exact word_image a.memory (images.valid _ sendMember) (images.stackApart _ sendMember)
      (images.scratchApart _ sendMember) (4 * i.val) (by change 4 * i.val + 4 ≤ 136; have := i.isLt; omega) (images.send i)
  · exact word_image a.memory (images.valid _ actionMember) (images.stackApart _ actionMember)
      (images.scratchApart _ actionMember) (4 * i.val) (by change 4 * i.val + 4 ≤ 140; have := i.isLt; omega) (images.action i)
  · exact word_image a.memory (images.valid _ zeroMember) (images.stackApart _ zeroMember)
      (images.scratchApart _ zeroMember) (4 * i.val) (by change 4 * i.val + 4 ≤ 40; have := i.isLt; omega) (images.zero i)
  · have member := copy_region target
    exact word_image a.memory (images.valid _ member) (images.stackApart _ member)
      (images.scratchApart _ member) (4 * i.val) (by change 4 * i.val + 4 ≤ 48; have := i.isLt; omega) (images.copy i)

theorem queue_entry {s child : State} {calls : CallWords} {target : Address} {actual : Nat} {challenge : Challenge}
    (a : QueueArguments s child target challenge) (stackLoan : StackLoan s) (scratchLoan : ScratchLoan s)
    (slotLoan : ChallengeLoan s challenge) (queue : QueueLoan s actual) (images : QueueCode s target)
    (scratchStack : (scratch s).Disjoint (stack s)) (slotStack : (slot s).Disjoint (stack s))
    (own : CodeLoan s (program calls s.pc)) : Discv5.SendPacket.ARM64.Entry actual child := by
  let stack1 := regionSlice (stack s) 1328 96
  let stack2 := regionSlice (stack s) 1232 96
  have stacked := stackRegion_valid s.sp 1520 stackLoan.available
  have eq1 : fromLocal (Discv5.SendPacket.ARM64.stack child) = stack1 := by
    unfold stack1 stack
    rw [stackRegion_slice s.sp 1520 1328 96 (by decide)]
    unfold Discv5.SendPacket.ARM64.stack fromLocal
    simp only [a.sp, BitVec.sub_sub]
    rfl
  have eq2 : fromLocal (Discv5.SendPacket.ARM64.actionStack child) = stack2 := by
    unfold stack2 stack
    rw [stackRegion_slice s.sp 1520 1232 96 (by decide)]
    unfold Discv5.SendPacket.ARM64.actionStack fromLocal
    simp only [a.sp, BitVec.sub_sub]
    rfl
  have stack1Fits : stack1.Valid := regionSlice_valid _ _ _ stacked (by change 1328 + 96 ≤ 1520; decide)
  have stack2Fits : stack2.Valid := regionSlice_valid _ _ _ stacked (by change 1232 + 96 ≤ 1520; decide)
  have inStack1 (p) (h : stack1.Contains p) : (stack s).Contains p :=
    regionSlice_inside _ _ _ stacked (by change 1328 + 96 ≤ 1520; decide) p h
  have inStack2 (p) (h : stack2.Contains p) : (stack s).Contains p :=
    regionSlice_inside _ _ _ stacked (by change 1232 + 96 ≤ 1520; decide) p h
  have stackNatural : child.sp.toNat = s.sp.toNat - 96 := by
    rw [a.sp, BitVec.toNat_sub]
    change (2^64 - 96 + s.sp.toNat) % 2^64 = s.sp.toNat - 96
    have bounds := s.sp.isLt
    have available := stackLoan.available
    have plus : 2^64 - 96 + s.sp.toNat = (s.sp.toNat - 96) + 2^64 := by omega
    rw [plus, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have packetLength : Discv5.SendPacket.ARM64.packetLength child = 63 := by
    unfold Discv5.SendPacket.ARM64.packetLength Discv5.SendPacket.ARM64.lengthField
      Discv5.SendPacket.ARM64.byteList Discv5.SendPacket.ARM64.scratch
    change (child.mem.read64 (packetList (child.readReg64 .x0) + 16#64)).toNat = 63
    rw [a.scratchPtr, a.packetCount]
    rfl
  have desc : fromLocal (Discv5.Action.ARM64.scratchLoan child) = regionSlice (scratch s) 16 8 := by
    unfold Discv5.Action.ARM64.scratchLoan Discv5.Action.ARM64.scratchField fromLocal
    rw [a.scratchPtr]
    rfl
  have lenField : fromLocal (Discv5.SendPacket.ARM64.headerLoan child) = regionSlice (scratch s) 6792 8 := by
    unfold Discv5.SendPacket.ARM64.headerLoan Discv5.SendPacket.ARM64.lengthField Discv5.SendPacket.ARM64.byteList
      Discv5.SendPacket.ARM64.scratch fromLocal
    rw [a.scratchPtr, BitVec.add_assoc]
    rfl
  have packet : fromLocal (Discv5.SendPacket.ARM64.input child) = regionSlice (scratch s) 6800 63 := by
    unfold Discv5.SendPacket.ARM64.input Discv5.SendPacket.ARM64.byteList Discv5.SendPacket.ARM64.scratch fromLocal
    rw [a.scratchPtr, packetLength, BitVec.add_assoc]
    rfl
  have endpoint : fromLocal (Discv5.SendPacket.ARM64.endpoint child) = regionSlice (slot s) 32 32 := by
    unfold Discv5.SendPacket.ARM64.endpoint fromLocal
    rw [a.endpointPtr]
    rfl
  obtain ⟨buffer, capacity, used⟩ := queue_fields a queue
  have bufferRegion : fromLocal (Discv5.Action.ARM64.loan child) = actionBuffer s := by
    unfold Discv5.Action.ARM64.loan fromLocal
    rw [buffer, capacity]
  have endpointFits : (regionSlice (slot s) 32 32).Valid := regionSlice_valid _ _ _ slotLoan.valid (by change 32 + 32 ≤ 136; decide)
  have inSlot (p) (h : (regionSlice (slot s) 32 32).Contains p) : (slot s).Contains p :=
    regionSlice_inside _ _ _ slotLoan.valid (by change 32 + 32 ≤ 136; decide) p h
  have inScratch (off n : Nat) (fits : off + n ≤ 65536) (p) (h : (regionSlice (scratch s) off n).Contains p) :
      (scratch s).Contains p := regionSlice_inside _ _ _ scratchLoan.valid fits p h
  have shape (r : Discv5.Baseline.Region) (member : r ∈ Discv5.SendPacket.ARM64.readRegions child) (p : Address)
      (inside : r.Contains p) : (scratch s).Contains p ∨ (slot s).Contains p ∨
        ∃ code ∈ sendCode target, code.Contains p := by
    unfold Discv5.SendPacket.ARM64.readRegions at member
    simp only [List.mem_cons] at member
    change (fromLocal r).Contains p at inside
    rcases member with (rfl | rfl | rfl | rfl | childImages)
    · rw [lenField] at inside
      exact .inl (inScratch 6792 8 (by decide) _ inside)
    · rw [packet] at inside
      exact .inl (inScratch 6800 63 (by decide) _ inside)
    · rw [endpoint] at inside
      exact .inr (.inl (inSlot _ inside))
    · rw [desc] at inside
      exact .inl (inScratch 16 8 (by decide) _ inside)
    · exact .inr (.inr ⟨fromLocal r, code_membership a r childImages, inside⟩)
  obtain ⟨sendImage, actionImage, zeroImage, copyImage⟩ := queue_images a images
  have savedWord : decode ((words calls)[50]!) = some (.ldp .W64 false .x27 .x28 (.Offset .sp 80#64)) := by
    change decode 0xa94573fb#32 = _
    decide +kernel
  obtain ⟨retAligned, retExec⟩ := CodeLoan.resume a.memory own ⟨50, by decide⟩ _ savedWord
  refine ⟨a.live, sendImage, actionImage, zeroImage, copyImage, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r member; exact images.valid _ (code_membership a r member)
  · rw [a.targetPC]; exact images.below
  · rw [stackNatural]; have := stackLoan.available; omega
  · rw [stackNatural]; have := stackLoan.available; have := stackLoan.aligned; omega
  · intro i hi
    change child.mem.canRead ((fromLocal (Discv5.SendPacket.ARM64.stack child)).base + BitVec.ofNat 64 i) 1 = true
    rw [eq1]
    exact a.memory.reads _ _ (stackLoan.read _ (inStack1 _ (caller_region_contains_offset stack1 stack1Fits i hi)))
  · change child.mem.canWrite (fromLocal (Discv5.SendPacket.ARM64.stack child)).base 96 = true
    rw [eq1, a.memory.writes]
    have w := Crypto.ARM64.Imported.caller_region_write s.mem stack1 stack1Fits
      (fun p h => stackLoan.write p (inStack1 p h)) 0 96 (by change 0 + 96 ≤ 96; decide)
    simpa only [BitVec.add_zero] using w
  · intro i hi
    change child.mem.canRead ((fromLocal (Discv5.SendPacket.ARM64.actionStack child)).base + BitVec.ofNat 64 i) 1 = true
    rw [eq2]
    exact a.memory.reads _ _ (stackLoan.read _ (inStack2 _ (caller_region_contains_offset stack2 stack2Fits i hi)))
  · change child.mem.canWrite (fromLocal (Discv5.SendPacket.ARM64.actionStack child)).base 96 = true
    rw [eq2, a.memory.writes]
    have w := Crypto.ARM64.Imported.caller_region_write s.mem stack2 stack2Fits
      (fun p h => stackLoan.write p (inStack2 p h)) 0 96 (by change 0 + 96 ≤ 96; decide)
    simpa only [BitVec.add_zero] using w
  · change (child.readReg64 .x0).toNat + 8080 ≤ 2^64
    rw [a.scratchPtr]
    have h := scratchLoan.valid
    change (s.readReg64 .x0).toNat + 65536 ≤ 2^64 at h
    omega
  · rw [packetLength]; decide
  · change (fromLocal (Discv5.SendPacket.ARM64.endpoint child)).Valid
    rw [endpoint]; exact endpointFits
  · change child.mem.canRead (fromLocal (Discv5.SendPacket.ARM64.endpoint child)).base 32 = true
    rw [endpoint]
    exact a.memory.reads _ _ (Crypto.ARM64.Imported.caller_region_read s.mem (slot s) slotLoan.valid slotLoan.read
      32 32 (by change 32 + 32 ≤ 136; decide))
  · change child.mem.canRead (fromLocal (Discv5.SendPacket.ARM64.headerLoan child)).base 8 = true
    rw [lenField]; exact a.memory.reads _ _ (scratch_reads s scratchLoan 6792 8 (by decide))
  · change child.mem.canRead (fromLocal (Discv5.SendPacket.ARM64.input child)).base (Discv5.SendPacket.ARM64.packetLength child) = true
    rw [packet, packetLength]; exact a.memory.reads _ _ (scratch_reads s scratchLoan 6800 63 (by decide))
  · rw [a.scratchPtr]
    have h := scratchLoan.valid
    change (s.readReg64 .x0).toNat + 65536 ≤ 2^64 at h
    omega
  · change child.mem.canRead (child.readReg64 .x0 + 16#64) 8 = true
    rw [a.scratchPtr]; exact a.memory.reads _ _ (scratch_reads s scratchLoan 16 8 (by decide))
  · unfold Discv5.Action.ARM64.countField
    rw [buffer]; exact a.memory.reads _ _ queue.countRead
  · rw [buffer]; exact a.memory.reads _ _ queue.capacityRead
  · change (child.readReg64 .x0 + 16#64).toNat % 8 = 0
    rw [a.scratchPtr]; exact queue.fieldAligned
  · rw [buffer]; exact queue.bufferAligned
  · change (⟨Discv5.Action.ARM64.buffer child, actual⟩ : Region).Valid
    rw [buffer, ← queue.capacity]; exact queue.valid
  · rw [capacity]; exact queue.capacity
  · rw [used]; exact queue.usedFits
  · rw [used]; exact queue.usedAligned
  · rw [buffer, a.memory.writes]; exact queue.write
  · intro r member
    have outside (p : Address) (h : r.Contains p) : ¬ (stack s).Contains p := by
      rcases List.mem_cons.mp member with same | read
      · subst r
        change (fromLocal (Discv5.Action.ARM64.loan child)).Contains p at h
        rw [bufferRegion] at h
        exact fun hit => queue.stackApart p ⟨h, hit⟩
      · rcases shape r read p h with scratch | endpoint | ⟨code, linked, visible⟩
        · exact fun hit => scratchStack p ⟨scratch, hit⟩
        · exact fun hit => slotStack p ⟨endpoint, hit⟩
        · exact fun hit => images.stackApart code linked p ⟨visible, hit⟩
    constructor <;> intro p hp h
    · change (fromLocal (Discv5.SendPacket.ARM64.stack child)).Contains p at h
      rw [eq1] at h
      exact outside p hp (inStack1 _ h)
    · change (fromLocal (Discv5.SendPacket.ARM64.actionStack child)).Contains p at h
      rw [eq2] at h
      exact outside p hp (inStack2 _ h)
  · intro r member p hr hb
    change (fromLocal (Discv5.Action.ARM64.loan child)).Contains p at hb
    rw [bufferRegion] at hb
    rcases shape r member p hr with scratch | endpoint | ⟨code, linked, visible⟩
    · exact queue.scratchApart p ⟨hb, scratch⟩
    · exact queue.slotApart p ⟨hb, endpoint⟩
    · exact images.bufferApart code linked p ⟨visible, hb⟩
  · change (child.readReg64 .lr).toNat % 4 = 0
    rw [a.returnPC]; exact retAligned
  · change child.mem.canExec (child.readReg64 .lr) 4 = true
    rw [a.returnPC]; exact retExec
  · intro r member h
    change (fromLocal r).Contains (child.readReg64 .lr) at h
    rw [a.returnPC] at h
    exact images.returnOutside _ (code_membership a r member) h
  · intro i hi
    let p := s.pc + 200#64 + BitVec.ofNat 64 i
    have inCode : Within (program calls s.pc).base (program calls s.pc).code.length p := by
      refine ⟨200 + i, by change 200 + i < 228; omega, ?_⟩
      change s.pc + 200#64 + BitVec.ofNat 64 i = s.pc + BitVec.ofNat 64 (200 + i)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    have off := own.stackApart p inCode
    change ¬ (fromLocal (Discv5.SendPacket.ARM64.stack child)).Contains (child.readReg64 .lr + BitVec.ofNat 64 i) ∧
      ¬ (fromLocal (Discv5.SendPacket.ARM64.actionStack child)).Contains (child.readReg64 .lr + BitVec.ofNat 64 i) ∧
      ¬ (fromLocal (Discv5.Action.ARM64.loan child)).Contains (child.readReg64 .lr + BitVec.ofNat 64 i)
    rw [eq1, eq2, bufferRegion, a.returnPC]
    exact ⟨fun h => off (inStack1 p h), fun h => off (inStack2 p h), images.returnOffBuffer i hi⟩

end Discv5.SendWhoareyou.ARM64
