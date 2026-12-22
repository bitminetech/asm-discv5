import ImportedProofs.Secp256k1Sign.DatagramEmptyLoadRISCV64

namespace Discv5.OnDatagram.RISCV64.Example

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.UserRAM (total ordinary machine Board Backed machine_board machine_byte)
open Discv5.Reseed.RISCV64 (VirtualState PeerPlatform TranslatedMemory)
open Crypto.AES128CTR.RISCV64 (CtrRoutine literals)
open Crypto.Baseline (Region)

set_option maxRecDepth 55000
set_option maxHeartbeats 5800000

open Discv5.PacketDecode.RISCV64 (scope inputBuffer nodeIdBuffer headerBuffer stackBuffer
  imageRegion protocolRegion ctrRegion constantRegion linkedAddress ctrAddress literalAddress
  fetchExtent protocolBytes Readable Writable WrapperLoaded DatagramLoader)
open Discv5.MessageDecrypt.RISCV64 (childView child_executable child_code_readonly child_scoped)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.AES128CTR.RISCV64 (CtrCodeLoaded CtrLiteralsLoaded)

variable {s : CPU} {m : RegisterMachine}
open Discv5.RISCV64.UserRAM (Resident resident)
open Discv5.PacketDecode.RISCV64 (Deployment copySites resumePC LoadPlatform authBase loadBEAddress)
open Discv5.RISCV64.UserRAM (Scalar unmasked mode)
open Discv5.RISCV64.LinuxRAM (OrdinaryRead)
open Discv5.LoadBE.RISCV64 (EnvironmentSame LinuxBoundary textRegion byteLoan)
open Discv5.Reseed.RISCV64 (readView)
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail

theorem Mounted.loads (a : Mounted s) (h : Running runtime m s) :
    LoadPlatform decoder.layout ordinary .node (childView loan s) m := by
  constructor
  · have known : ∀ i : Fin LoadBE.Image.riscv64Bytes.length,
        let q := 0x411c0#64 + BitVec.ofNat 64 i.val
        (0x40000 ≤ q.toNat ∧ q.toNat < 0x50000) ∧
          contents q = LoadBE.RISCV64.imageByte i.val := by decide +kernel
    exact fun j hj => (a.image _ (known ⟨j,hj⟩).1).trans (known ⟨j,hj⟩).2
  · intro offset width bound
    change offset + width ≤ 24 at bound
    have hit (j : Nat) (hj : j < width) :
        (textRegion 0x411c0).Contains
          (loadBEAddress .node + BitVec.ofNat 64 offset + BitVec.ofNat 64 j) := by
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      let q := BitVec.ofNat 64 0x411c0 + BitVec.ofNat 64 (offset+j)
      change 0x411c0 ≤ q.toNat ∧ q.toNat < 0x411c0+24
      unfold q
      rw [image_index (by omega)]
      omega
    apply child_executable
    · apply (allPerm_true_iff _ (·.x) _ _).mpr
      intro j hj
      rw [← h.permission]
      exact text _ (decoder_text _ (.inr (.inr (.inl (hit j hj)))))
    · exact fun j hj => load_grant _ (hit j hj)
  · intro ready q sys frame view
    apply load_ram ((board h).transfer sys) ((populated h).retain frame) view
    intro p hp
    change (byteLoan (authBase s + 16#64) 8).Contains p at hp
    unfold authBase PacketDecode.RISCV64.clearBase PacketDecode.RISCV64.frameBase at hp
    rw [a.top] at hp
    change 0xe0000-1152+656+23+16 ≤ p.toNat ∧ p.toNat < 0xe0000-1152+656+23+16+8 at hp
    refine .inr (.inr ?_)
    change 0xe0000-2640 ≤ p.toNat ∧ p.toNat < 0xe0000
    omega

end Discv5.OnDatagram.RISCV64.Example
