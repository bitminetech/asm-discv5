import ImportedProofs.Discv5PacketEncode.RISCV64WordSite

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view advanceData)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.Copy.RISCV64 (pointer count sourcePointer)

set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

variable {linked : LinkedImage} {base stop : Address} {p : Placement} {s : Machine}

variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

variable {t : Machine} {addr : Address}

theorem WordSite.mapping (site : WordSite linked p base stop l f i text s)
    (words : ∀ j < 3, OwnedWord l f (addr + BitVec.ofNat 64 (8*j))) :
    HeaderMapping p addr := by
  refine ⟨fun j hj => site.contiguous _ (words j hj),?_⟩
  intro j hj k hk u hu v hv same
  exact site.host.current.site.unique _ (.inr ((words k hk).owned u hu)) _
    ((words j hj).owned v hv) (congrArg BitVec.toNat same)

theorem WordSite.stack_mapping (site : WordSite linked p base stop l f i text s)
    (w : Workspace l f i text) {off : Nat}
    (room : off + 24 ≤ f.privateSize) (aligned : off % 8 = 0) :
    HeaderMapping p (f.workingSP + BitVec.ofNat 64 off) := by
  apply site.mapping
  intro j hj
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact .stack w (by omega) (by omega)

theorem WordSite.aad_mapping (site : WordSite linked p base stop l f i text s)
    (w : Workspace l f i text) : HeaderMapping p (l.head + 528#64) := by
  apply site.mapping
  intro j hj
  change OwnedWord l f (l.head + BitVec.ofNat 64 528 + BitVec.ofNat 64 (8*j))
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact .header w (by omega) (by omega)

theorem WordSite.wire_mapping (site : WordSite linked p base stop l f i text s)
    (w : Workspace l f i text) (sizes : Buffers l i a) : HeaderMapping p l.packet.base :=
  site.mapping fun j hj => .packet w sizes (by omega) (by omega)

theorem WordSite.buffer_mappings (site : WordSite linked p base stop l f i text s)
    (w : Workspace l f i text) (arch : f.isa = .riscv64) :
    HeaderMapping p f.plain.base ∧ HeaderMapping p f.masked.base ∧ HeaderMapping p f.ciphertext.base := by
  rw [f.list_addresses.1,f.list_addresses.2.1,f.list_addresses.2.2.1]
  simp only [Frame.listBias,arch]
  exact ⟨site.stack_mapping w (off := 112) (by rw [Frame.privateSize,arch]; decide) (by decide),
    site.stack_mapping w (off := 632) (by rw [Frame.privateSize,arch]; decide) (by decide),
    site.stack_mapping w (off := 1152) (by rw [Frame.privateSize,arch]; decide) (by decide)⟩

end Discv5.PacketEncode.RISCV64
