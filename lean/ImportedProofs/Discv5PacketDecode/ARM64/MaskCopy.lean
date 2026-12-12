import ImportedProofs.Discv5MessageDecrypt.ARM64.Trace
import ImportedProofs.Discv5PacketDecode.ARM64.MaskMemory
import ImportedProofs.Discv5PacketDecode.ARM64.CtrArgs

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.Baseline (Region CallAccess)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside stackRegion_aligned)
open Discv5.Copy.ARM64 (Within)
open Discv5.MessageDecrypt.ARM64 (branch_trace)
open EthLibPacket.Networking.Discv5 (NodeId)

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

def maskedSource (s : State) (packet : ByteList) : Region :=
  regionSlice (inputBuffer s packet.size) (packet.offset + 16) (masked packet.bytes).length

def maskedTarget (s : State) (packet : ByteList) : Region :=
  regionSlice (stackBuffer s) 1448 (masked packet.bytes).length

theorem masked_source_fit {packet : ByteList} (layout : packet.WellFormed) (size : wellSized packet) :
    packet.offset + 16 + (masked packet.bytes).length ≤ packet.size := by
  rw [masked_length]
  have := layout.2.2.2
  have := layout.2.2.1
  have := size.1
  have := Nat.min_le_right 496 (packet.bytes.size - 16)
  omega

theorem masked_target_fit (s : State) (packet : ByteList) :
    1448 + (masked packet.bytes).length ≤ (stackBuffer s).bytes := by
  rw [masked_length]
  have := Nat.min_le_left 496 (packet.bytes.size - 16)
  change 1448 + min 496 (packet.bytes.size - 16) ≤ 2560
  omega

private theorem resume_decoded (calls : CallWords) :
    Crypto.Poly1305.ARM64.decodeAt (fun addr => program addr calls) 156 =
      some (.logicalShift .W64 .ORR .x0 .xzr .x20 .LSL 0) := rfl

structure FirstCopy (base copy : Addr) (s t : State) (packet : ByteList) : Prop where
  pc : t.pc = copy
  link : t.readReg64 .lr = base + 156#64
  dest : Discv5.Copy.ARM64.destination t = (maskedTarget s packet).base
  src : Discv5.Copy.ARM64.source t = (maskedSource s packet).base
  size : Discv5.Copy.ARM64.size t = (masked packet.bytes).length
  stack : t.sp = localBase s
  memory : t.mem = maskMemory s packet
  admitted : Discv5.Copy.ARM64.Entry t

def firstCopyPrefixTrace (base copy : Addr) (s : State) (packet : ByteList) : List InstructionObservation :=
  maskPrefixTrace base s.sp (s.readReg64 .x0) (packetPayload s packet) (s.readReg64 .x2) packet.bytes.size ++
    [⟨base + 152#64, copy, localBase s, localBase s, []⟩]

theorem Entry.mask_copy_entry {base copy ctr loadBE : Addr} {calls : CallWords} {s : State}
    {packet : ByteList} {nodeId : NodeId} (entry : Entry base copy ctr loadBE calls s packet nodeId)
    (well : wellSized packet) (placed : (⟨copy, 48⟩ : Region).Disjoint (imageRegion base)) :
    ∃ events, LinkedExecution (imageAt base copy ctr loadBE calls) s events (called (maskCopyState s packet) copy) ∧
      events.length ≤ 39 ∧ FirstCopy base copy s (called (maskCopyState s packet) copy) packet ∧
      events = firstCopyPrefixTrace base copy s packet := by
  let t := maskCopyState s packet
  let u := called t copy
  obtain ⟨events, initial, budget, pc, live, dest, src, count, stack, mem, exactHead⟩ := entry.mask_copy_ready well
  have dec := (first_copy_decoded calls).trans entry.relocations.copyMasked
  have call := call_linked (copy := copy) (ctr := ctr) (loadBE := loadBE) pc (by decide) dec
    (initial.keeps_code entry.wrapperImage) live
  have ran := initial.append call
  have dstEq : Discv5.Copy.ARM64.destination u = (maskedTarget s packet).base := by
    change t.readReg64 .x0 = _
    rw [dest, local_base_eq, BitVec.add_assoc]
    rfl
  have srcEq : Discv5.Copy.ARM64.source u = (maskedSource s packet).base := by
    change t.readReg64 .x1 = _
    rw [src, packetPayload, BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  have countEq : Discv5.Copy.ARM64.size u = (masked packet.bytes).length := count
  have lr : u.readReg64 .lr = base + 156#64 := by
    change t.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have resume : (program base calls).fetch (u.readReg64 .lr) =
      some (.logicalShift .W64 .ORR .x0 .xzr .x20 .LSL 0) :=
    fetch_at (s := u.setPC (u.readReg64 .lr)) lr (by decide) (resume_decoded calls)
  have memory : u.mem = maskMemory s packet := mem
  have sourceFits := masked_source_fit entry.packetLayout well
  have source := entry.packetAccess.slice (packet.offset + 16) (masked packet.bytes).length sourceFits
  have target := entry.stackAccess.slice 1448 (masked packet.bytes).length (masked_target_fit s packet)
  have uSource : Readable u.mem ⟨Discv5.Copy.ARM64.source u, Discv5.Copy.ARM64.size u⟩ := by
    rw [srcEq, countEq]
    change Readable u.mem (maskedSource s packet)
    exact ⟨source.valid, fun p h => memory ▸ maskMemory_read _ _ _ _ (source.bytes p h)⟩
  have uTarget : Writable u.mem ⟨Discv5.Copy.ARM64.destination u, Discv5.Copy.ARM64.size u⟩ := by
    rw [dstEq, countEq]
    change Writable u.mem (maskedTarget s packet)
    exact ⟨⟨target.valid, fun p h => memory ▸ maskMemory_read _ _ _ _ (target.bytes p h)⟩,
      fun p h => by rw [memory, maskMemory_write]; exact target.writes p h⟩
  have stackAlign : u.sp.toNat % 16 = 0 := by
    change t.sp.toNat % 16 = 0
    rw [stack]
    exact stackRegion_aligned _ 1136 entry.stackAligned (by decide) (by have := entry.stackAvailable; omega)
  have ret := caller_region_contains_offset (imageRegion base) (span_valid entry.wrapperImage) 156 (by change 156 < 644; decide)
  have targetHeld (p : Addr) (h : (maskedTarget s packet).Contains p) :
      (scope base copy ctr loadBE s packet.size).exclusive p :=
    .inr (regionSlice_inside _ _ _ entry.stackAccess.valid (masked_target_fit s packet) p h)
  have child : Discv5.Copy.ARM64.Entry u := by
    refine copy_actual_entry _ (ran.keeps_code entry.wrapperImage) resume
      (ran.keeps_code entry.copyImage) live stackAlign uSource uTarget ?_ ?_ ?_
    · intro inside
      rw [lr] at inside
      exact placed _ ⟨inside, ret⟩
    · intro p both
      obtain ⟨code, hit⟩ := both
      rw [dstEq, countEq] at hit
      exact entry.exclusive p (targetHeld p hit) (.inr (.inr (.inr (.inr (.inr (.inl code))))))
    · intro p both
      obtain ⟨source, hit⟩ := both
      rw [srcEq, countEq] at source
      rw [dstEq, countEq] at hit
      exact entry.exclusive p (targetHeld p hit)
        (.inl (regionSlice_inside _ _ _ entry.packetAccess.valid sourceFits p source))
  exact ⟨_, ran, by rw [List.length_append]; change events.length + 1 ≤ 39; omega,
    ⟨rfl, lr, dstEq, srcEq, countEq, stack, memory, child⟩, by
      unfold firstCopyPrefixTrace
      rw [exactHead, branch_trace, pc, stack]⟩

end Discv5.PacketDecode.ARM64
