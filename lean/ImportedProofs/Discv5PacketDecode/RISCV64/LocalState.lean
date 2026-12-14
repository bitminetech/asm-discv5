import ImportedProofs.Discv5PacketDecode.RISCV64.Setup
import Proofs.ARM64.ImportedEntryInterference

namespace Discv5.PacketDecode.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Baseline (Region)
open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (regionSlice_inside regionSlice_valid)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset
  read8_of_cell entry_read64_cells)
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.Reseed.RISCV64 (SamePermission)
open EthLibPacket.Networking.Discv5 (NodeId)

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

def savedValid {linked : LinkedImage} {s : CPU} {packet : ByteList} {nodeId : NodeId}
    (entry : Entry linked s packet nodeId) : (savedBuffer s).Valid :=
  regionSlice_valid _ _ _ entry.stackAccess.valid (by change 1488 + 104 ≤ 2640; decide)

theorem saved_inside_stack {linked : LinkedImage} {s : CPU} {packet : ByteList} {nodeId : NodeId}
    (entry : Entry linked s packet nodeId) {a : Addr}
    (inside : (savedBuffer s).Contains a) : (stackBuffer s).Contains a :=
  regionSlice_inside _ _ _ entry.stackAccess.valid (by change 1488 + 104 ≤ 2640; decide) a inside

theorem saveMemory_outside {linked : LinkedImage} {s : CPU} {packet : ByteList} {nodeId : NodeId}
    (entry : Entry linked s packet nodeId) (address : Addr)
    (apart : ¬ (savedBuffer s).Contains address) :
    (saveMemory s).cells address = s.mem.cells address := by
  have outside := caller_outside_delta _ (savedValid entry) address apart
  rw [saved_base] at outside
  exact writeWords_outside s.mem (frameBase s) (savedWord s) 13 address outside

theorem saveMemory_shared {linked : LinkedImage} {s : CPU} {packet : ByteList} {nodeId : NodeId}
    (entry : Entry linked s packet nodeId) (address : Addr)
    (shared : (scope linked s packet.size).shared address) :
    (saveMemory s).cells address = s.mem.cells address :=
  saveMemory_outside entry address
    (fun inside => entry.exclusive address (.inr (saved_inside_stack entry inside)) shared)

theorem setup_loaded {linked : LinkedImage} {s : CPU} {packet : ByteList} {nodeId : NodeId}
    (entry : Entry linked s packet nodeId) :
    WrapperLoaded linked (linkedAddress linked) (setupState linked s).mem := by
  rw [(setup_shape linked s).2.2.2.2.2.2.2]
  intro off bound
  have fit : off < fetchExtent := by rw [image_extent] at bound; exact Nat.lt_trans bound (by decide)
  have address := caller_region_contains_offset (imageRegion linked) (image_fits linked) off fit
  exact (read8_of_cell _ (saveMemory_shared entry _ (.inr (.inr (.inr (.inr (.inl address))))))).trans
    (entry.loaded off bound)

theorem setup_count {linked : LinkedImage} {s : CPU} {packet : ByteList} {nodeId : NodeId}
    (entry : Entry linked s packet nodeId) :
    ((setupState linked s).reg 21).toNat = packet.bytes.size := by
  have large : 24 ≤ packet.size := by obtain ⟨header, _, _, payload⟩ := entry.packetLayout; omega
  have count := entry.packetEncoding.count
  have same : (saveMemory s).read64 (s.reg 10 + 16#64) = s.mem.read64 (s.reg 10 + 16#64) := by
    apply entry_read64_cells
    intro i bound
    have atInput := caller_region_contains_offset (inputBuffer s packet.size) entry.packetAccess.valid
      (16 + i) (by change 16 + i < packet.size; omega)
    have shared := saveMemory_shared entry _ (.inl atInput)
    simpa only [BitVec.ofNat_add, ← BitVec.add_assoc] using shared
  rw [(setup_shape linked s).2.2.2.2.2.2.1, same, count, BitVec.toNat_ofNat]
  have fit := entry.packetAccess.valid
  have size : (s.reg 10).toNat + packet.size ≤ 2^64 := fit
  obtain ⟨head, _, _, payload⟩ := entry.packetLayout
  exact Nat.mod_eq_of_lt (by omega)

theorem local_step {linked : LinkedImage} {s : CPU} {offset : Nat}
    {site : Site} {op : Op}
    (resolved : siteAt linked offset = some site) (projected : scalarOp site.instr = some op)
    (valid : validOperands op = true)
    (pc : s.pc = linkedAddress linked + BitVec.ofNat 64 offset)
    (loaded : WrapperLoaded linked (linkedAddress linked) s.mem)
    (executable : s.mem.canExec (linkedAddress linked) fetchExtent = true)
    (allowed : ∀ action ∈ op.accesses s, action.permitted s.mem = true) :
    LogicalLocalPath linked (linkedAddress linked) s [site]
      ((⟨op, site.encoding.width⟩ : Instruction).step s) := by
  have member := siteAt_member resolved
  rw [← siteAt_offset resolved] at pc
  have bits : instructionBits s.mem s.pc = site.encoding.fetchResult := by
    rw [pc, fetchWord member loaded]
    cases site.encoding <;> rfl
  obtain ⟨even, fetch⟩ := localFetchPermissions member pc (image_fits linked) (image_aligned linked)
    loaded executable
  exact .cons ⟨member, pc, projected, even, fetch, bits, valid, allowed⟩ (.nil _)

end Discv5.PacketDecode.RISCV64
