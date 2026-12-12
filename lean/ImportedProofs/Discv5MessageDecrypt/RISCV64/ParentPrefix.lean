import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentGuardRun

namespace Discv5.MessageDecrypt.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Reference (AES128Key ByteList)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (SamePermission)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

def guardEntry (linked : LinkedImage) (s : CPU) := parentSetup linked s
def guardChecked (linked : LinkedImage) (s : CPU) := guardExit (guardEntry linked s)

structure ParentGate (linked : LinkedImage) (s t u : CPU) (packet : ByteList) (header : Header) : Prop where
  first : LogicalLocalPath linked (wrappedAddress linked) s (prologue linked) t
  guard : GuardPath linked t (guardSites linked t) u
  taken : u.pc = wrappedAddress linked +
    (if (sealed packet.bytes header).size < 17 then 130#64 else 68#64)
  ticks : (guardSites linked t).length = if (sealed packet.bytes header).size < 17 then 4 else 6
  count : (u.reg 22#5).toNat = (sealed packet.bytes header).size
  aadSize : (u.reg 21#5).toNat = header.associated.size
  sp : u.reg 2#5 = privateStack s
  header : u.reg 9#5 = s.reg 10#5
  key : u.reg 18#5 = s.reg 11#5
  packet : u.reg 19#5 = s.reg 12#5
  message : u.reg 20#5 = s.reg 13#5
  memory : u.mem = saveMemory s
  loaded : WrapperLoaded linked (wrappedAddress linked) u.mem
  executable : u.mem.canExec (wrappedAddress linked) extent = true

structure GateSetup (linked : LinkedImage) (s t : CPU) (packet : ByteList) (header : Header) : Prop where
  path : LogicalLocalPath linked (wrappedAddress linked) s (prologue linked) t
  pc : t.pc = s.pc + 46#64
  sp : t.reg 2#5 = privateStack s
  headerReg : t.reg 9#5 = s.reg 10#5
  keyReg : t.reg 18#5 = s.reg 11#5
  packetReg : t.reg 19#5 = s.reg 12#5
  messageReg : t.reg 20#5 = s.reg 13#5
  memory : t.mem = saveMemory s
  headerCount : (t.reg 21#5).toNat = header.associated.size
  packetCount : (t.reg 22#5).toNat = packet.bytes.size

private theorem gate_setup {linked : LinkedImage} {s : CPU} {packet : ByteList}
    {header : Header} {key : AES128Key} {capacity : Nat}
    (entry : ParentEntry linked s packet header key capacity) :
    GateSetup linked s (guardEntry linked s) packet header := by
  obtain ⟨pc, sp, hdr, key, packet, message, _, _, mem⟩ := parent_setup_shape linked s
  obtain ⟨h, p⟩ := setup_counts entry
  exact ⟨setup_executed entry, pc, sp, hdr, key, packet, message, mem, h, p⟩

private theorem gate_from_setup {linked : LinkedImage} {s t : CPU} {packet : ByteList}
    {header : Header} {key : AES128Key} {capacity : Nat}
    (entry : ParentEntry linked s packet header key capacity)
    (setup : GateSetup linked s t packet header) : ParentGate linked s t (guardExit t) packet header := by
  have loaded : WrapperLoaded linked (wrappedAddress linked) t.mem := by
    intro j h
    have fit : j < (wrapperCode linked).bytes := by
      change j < extent
      rw [image_extent] at h
      exact h
    have member := caller_region_contains_offset (wrapperCode linked) (wrapper_fits linked) j fit
    have constant := save_memory_shared entry _ (.inr (.inr (.inr (.inl member))))
    rw [setup.memory]
    exact (read8_of_cell _ constant).trans (entry.loaded j h)
  have x : t.mem.canExec (wrappedAddress linked) extent = true :=
    (Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm setup.path.permissions
      (·.x) (wrappedAddress linked) extent).symm.trans entry.executable
  have tpc : t.pc = wrappedAddress linked + 46#64 := setup.pc.trans (by rw [entry.pc])
  have ran := guard_path tpc loaded x
  obtain ⟨_, _, decoded⟩ := entry.matched
  have enough : (t.reg 21#5).toNat ≤ (t.reg 22#5).toNat := by
    rw [setup.headerCount, setup.packetCount]
    exact decoded.associated_bounds.2.2
  obtain ⟨count, taken⟩ := guard_uses_matching_packet decoded t setup.packetCount setup.headerCount
  have memEq := (guard_fields t).2
  refine ⟨setup.path, ran, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, memEq.trans setup.memory,
    memEq ▸ loaded, memEq ▸ x⟩
  · rw [taken, tpc]
    split_ifs <;> rw [BitVec.add_assoc] <;> rfl
  · simp only [guardSites, if_neg (Nat.not_lt_of_ge enough), count]
    split <;> rfl
  · rw [guard_count t enough]
    exact count
  · have h := guard_keeps_register t (21#5) (by decide) (by decide)
    exact (congrArg BitVec.toNat h).trans setup.headerCount
  · exact (guard_keeps_register t (2#5) (by decide) (by decide)).trans setup.sp
  · exact (guard_keeps_register t (9#5) (by decide) (by decide)).trans setup.headerReg
  · exact (guard_keeps_register t (18#5) (by decide) (by decide)).trans setup.keyReg
  · exact (guard_keeps_register t (19#5) (by decide) (by decide)).trans setup.packetReg
  · exact (guard_keeps_register t (20#5) (by decide) (by decide)).trans setup.messageReg

theorem parent_gate {linked : LinkedImage} {s : CPU} {packet : ByteList}
    {header : Header} {key : AES128Key} {capacity : Nat}
    (entry : ParentEntry linked s packet header key capacity) :
    ParentGate linked s (guardEntry linked s) (guardChecked linked s) packet header :=
  gate_from_setup entry (gate_setup entry)

#print axioms parent_gate
end Discv5.MessageDecrypt.RISCV64
