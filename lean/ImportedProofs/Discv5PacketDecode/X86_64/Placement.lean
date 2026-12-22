import ImportedProofs.Discv5PacketDecode.X86_64.CtrLayout
import ImportedProofs.Discv5PacketDecode.X86_64.Copy

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline Crypto.AES128CTR.X86_64
open Crypto.ARM64.Imported (address_reconstruct caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.X86_64 (Event byteView_read byteView_write64)
open Crypto.Poly1305.X86_64 (Readable Writable)

theorem Program.executable_shared {p : Program} {s : Cpu} {n : Nat} {x : Val}
    (code : p.executable x) : (p.scope s n).shared x :=
  .inr (.inr (.inr (.inr (.inr (.inl code)))))

theorem Entry.images_frame {p : Program} {a : Authority} {initial current next : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} (entry : Entry p a initial packet node)
    (loaded : Images p current)
    (frame : ∀ x, (p.scope initial packet.size).shared x → next.mem.read x = current.mem.read x) :
    Images p next := by
  have reads (r : Region) (valid : r.Valid) (covered : ∀ x, r.Contains x → p.executable x) :
      (List.range r.bytes).map (fun i => UInt8.ofBitVec (next.mem.read (r.base + BitVec.ofNat 64 i))) =
      (List.range r.bytes).map (fun i => UInt8.ofBitVec (current.mem.read (r.base + BitVec.ofNat 64 i))) := by
    apply List.map_congr_left
    intro i h
    rw [frame _ (Program.executable_shared (covered _ (caller_region_contains_offset r valid i (List.mem_range.mp h))))]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i h
    have inside := caller_region_contains_offset p.code entry.wrapperPlaced i h
    exact (frame _ (Program.executable_shared (.inl inside))).trans (loaded.wrapper i h)
  · exact (reads p.copyCode entry.copyPlaced (fun _ h => .inr (.inl h))).trans loaded.copy
  · exact (reads p.loadBECode entry.loadBEPlaced (fun _ h => .inr (.inr (.inl h)))).trans loaded.loadBE
  · intro r i h
    have held := Program.executable_shared (p := p) (s := initial) (n := packet.size)
      (.inr (.inr (.inr ⟨r, i, h, rfl⟩)))
    exact (congrArg UInt8.ofBitVec (frame _ held)).trans (loaded.ctr r i h)
  · intro i
    have inside := caller_region_contains_offset (literalRegion p.ctr) entry.literalsPlaced _ i.isLt
    rw [frame _ (.inr (.inr (.inr (.inr (.inl inside)))))]
    exact loaded.literals i

theorem Entry.code_at {p : Program} {a : Authority} {initial : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} (entry : Entry p a initial packet node)
    {offset : Nat} (fit : offset < extent) :
    canonical (p.wrapper + BitVec.ofNat 64 offset) = true ∧
      a.executable (p.wrapper + BitVec.ofNat 64 offset) := by
  have included := caller_region_contains_offset p.code entry.wrapperPlaced offset fit
  exact ⟨(entry.read _ (.inl (Program.executable_shared (.inl included)))).1, entry.code _ (.inl included)⟩

theorem Entry.call_target {p : Program} {a : Authority} {initial : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} (entry : Entry p a initial packet node) (c : Callee) :
    canonical (c.target p) = true := by
  have copyStart : canonical p.copy = true := by
    have fits := caller_region_contains_offset p.copyCode entry.copyPlaced 0 (by change 0 < 9; decide)
    exact (entry.read _ (.inl (Program.executable_shared (.inr (.inl (by simpa using fits)))))).1
  have loadStart : canonical p.loadBE = true := by
    have fits := caller_region_contains_offset p.loadBECode entry.loadBEPlaced 0 (by change 0 < 26; decide)
    exact (entry.read _ (.inl (Program.executable_shared (.inr (.inr (.inl (by simpa using fits))))))).1
  cases c <;> first
  | exact copyStart
  | exact loadStart
  | simpa only [Callee.target, BitVec.add_zero] using entry.ctrPlaced 0 (Nat.zero_le _)

def childSlot (initial : Cpu) : Region := regionSlice (stackRegion initial) 1424 8

theorem child_slot_base {initial before : Cpu} (sp : before.regs.get .rsp = privateStack initial) :
    (childSlot initial).base = before.regs.get .rsp - 8#64 := by
  simp only [childSlot, regionSlice, stackRegion, sp, privateStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem Entry.child_slot_valid {p : Program} {a : Authority} {initial : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} (entry : Entry p a initial packet node) :
    (childSlot initial).Valid :=
  regionSlice_valid _ _ _ entry.stack_valid (by simp [stackRegion])

theorem Entry.child_slot_inside {p : Program} {a : Authority} {initial : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} (entry : Entry p a initial packet node)
    {x : Val} (inSlot : (childSlot initial).Contains x) :
    (p.scope initial packet.size).exclusive x :=
  .inr (regionSlice_inside _ _ _ entry.stack_valid (by simp [stackRegion]) x inSlot)

theorem call_write_frame {initial before : Cpu} {target x : Val}
    (sp : before.regs.get .rsp = privateStack initial) (slot : (childSlot initial).Valid)
    (outside : ¬(childSlot initial).Contains x) :
    (CallState before target).mem.read x = before.mem.read x := by
  change (before.mem.writeSize .q (before.regs.get .rsp - 8#64) (before.rip + 5#64)).read x = _
  rw [← child_slot_base sp, ← byteView_read, byteView_write64]
  apply Crypto.ARM64.Imported.read8_write64_outside_ne
  intro i hit
  exact outside (hit ▸ caller_region_contains_offset (childSlot initial) slot i.val i.isLt)

theorem Entry.called_images {p : Program} {a : Authority} {initial before : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} (entry : Entry p a initial packet node)
    (loaded : Images p before) (sp : before.regs.get .rsp = privateStack initial) (target : Val) :
    Images p (CallState before target) :=
  entry.images_frame loaded (fun x shared =>
    call_write_frame sp entry.child_slot_valid (fun h => entry.apart x shared (entry.child_slot_inside h)))

theorem Entry.call_grants {p : Program} {a : Authority} {initial before : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} (entry : Entry p a initial packet node) (c : Callee)
    (pc : before.rip = c.pc p) (sp : before.regs.get .rsp = privateStack initial) :
    PermittedAccesses a before (c.op p) [⟨true, before.regs.get .rsp - 8#64, 8⟩] := by
  constructor
  · rintro x ⟨i, fit, rfl⟩
    rw [pc, Callee.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply entry.code_at
    change i < 5 at fit
    have site : c.site + 5 < extent := by cases c <;> decide
    omega
  · intro data present x access
    obtain rfl := List.mem_singleton.mp present
    obtain ⟨i, fit, rfl⟩ := access
    rw [← child_slot_base sp]
    have within := caller_region_contains_offset (childSlot initial) entry.child_slot_valid i fit
    exact entry.write _ (entry.child_slot_inside within)

end Discv5.PacketDecode.X86_64
