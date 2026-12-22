import ImportedProofs.Secp256k1Sign.DatagramEmptyLoadARM64

namespace Discv5.OnDatagram.ARM64.Example

open Arm64 Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (CtrRoutine literalProgram)
open Discv5.Baseline (Address)
open Discv5.Imported.Secp256k1LiftX.ARM64 (SaveAccess)
open Discv5.Copy.ARM64 (Entry Completed)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_perm writeWords_outside)
open Crypto.Baseline (Region)

set_option maxRecDepth 54000
set_option maxHeartbeats 5400000

open Discv5.PacketDecode.ARM64 (Readable Writable ctrRegion imageRegion stackBuffer
  inputBuffer nodeIdBuffer headerBuffer formatRegion literalRegion executable protocolBytes
  protocolOffset DatagramLoader)

theorem separate {r s : Region} (h : r.base.toNat + r.bytes ≤ s.base.toNat ∨
    s.base.toNat + s.bytes ≤ r.base.toNat) : r.Disjoint s := by
  rintro q ⟨⟨a,b⟩,⟨c,d⟩⟩
  omega

theorem above (k : CtrRoutine) : 0x244310 ≤ (ctrRegion decoder.ctr k).base.toNat := by
  cases k <;> decide +kernel

theorem high_image {q : Address}
    (h : executable 0x23ebe0 decoder.copy decoder.ctr decoder.loadBE q) :
    1048576 ≤ q.toNat ∧ (q.toNat < 0x242510 ∨ 0x244310 ≤ q.toNat) := by
  rcases h with h|h|h|⟨k,h⟩
  · change 0x23ebe0 ≤ q.toNat ∧ q.toNat < 0x23ebe0 + 644 at h
    omega
  · change 0x23e100 ≤ q.toNat ∧ q.toNat < 0x23e100 + 48 at h
    omega
  · change 0x23e1d0 ≤ q.toNat ∧ q.toNat < 0x23e1d0 + 32 at h
    omega
  · have bound := (above k).trans h.1
    omega

variable {v : State} (m : Mounted v)

include m in
theorem writable {r : Region} (lo : r.base.toNat + r.bytes ≤ 1048576) :
    Writable v.mem r := by
  refine ⟨⟨by unfold Region.Valid;omega,fun q _ => m.resident.read q 1⟩,?_⟩
  intro q hit
  exact m.resident.write (Nat.le_trans hit.2 lo)

include m in
theorem exclusive (q : Address)
    (own : (PacketDecode.ARM64.scope 0x23ebe0 decoder.copy decoder.ctr decoder.loadBE v
      input.inbound.size).exclusive q) :
    ¬(PacketDecode.ARM64.scope 0x23ebe0 decoder.copy decoder.ctr decoder.loadBE v
      input.inbound.size).shared q := by
  simp only [PacketDecode.ARM64.scope,headerBuffer,stackBuffer,Crypto.HMACSHA256.stackRegion,
    m.out,m.top] at own
  change (0x60088 ≤ q.toNat ∧ q.toNat < 0x60088+1064) ∨
    (0xdf600 ≤ q.toNat ∧ q.toNat < 0xdf600+2560) at own
  simp only [PacketDecode.ARM64.scope,inputBuffer,nodeIdBuffer,m.src,m.node]
  rintro (a|b|c|d|e)
  · change 0x61f90 ≤ q.toNat ∧ q.toNat < 0x61f90+1304 at a
    omega
  · change 0x10048 ≤ q.toNat ∧ q.toNat < 0x10048+32 at b
    omega
  · have lo : 1048576 ≤ q.toNat := le_trans (by decide +kernel) c.1
    omega
  · have lo : 1048576 ≤ q.toNat := le_trans (by decide +kernel) d.1
    omega
  · have lo := (high_image e).1
    omega

end Discv5.OnDatagram.ARM64.Example
