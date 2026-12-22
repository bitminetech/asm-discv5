import ImportedProofs.Secp256k1Sign.DatagramEmptyMountRISCV64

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

def template : CPU := ⟨0x41ac0,((((Vector.replicate 32 0).set 2 0xe0000).set 10 0x61f90).set
  11 0x10048).set 12 0x60088,memory⟩
def loan := scope .node template input.inbound.size
def decoder : Decoder := ⟨⟨id,loan.protected,loan.exclusive⟩,ordinary,placement,.node⟩

theorem Mounted.loan_eq (h : Mounted s) : scope .node s input.inbound.size = loan := by
  unfold scope inputBuffer nodeIdBuffer headerBuffer stackBuffer
  rw [h.src,h.node,h.top,h.out]
  rfl

theorem Mounted.borrow (h : Mounted s) : decoder.borrow input s = childView loan s := by
  unfold Decoder.borrow
  rw [show decoder.image = .node from rfl,h.loan_eq]

theorem ctr_bounds (k : CtrRoutine) :
    (ctrRegion .node k).Valid ∧ 0x469d0 ≤ (ctrRegion .node k).base.toNat ∧
      (ctrRegion .node k).base.toNat + (ctrRegion .node k).bytes ≤ 0x469d0 + 6268 := by
  unfold Region.Valid
  cases k <;> decide +kernel

theorem decoder_text (q : Addr) (x : PacketDecode.RISCV64.executable .node q) : executable q := by
  unfold executable
  rcases x with w|c|l|⟨k,t⟩
  · change 0x41ac0 ≤ q.toNat ∧ q.toNat < 0x41ac0+576 at w
    omega
  · exact copy_text _ c
  · change 0x411c0 ≤ q.toNat ∧ q.toNat < 0x411c0+24 at l
    omega
  · have b := ctr_bounds k
    unfold Region.Contains at t
    omega

theorem shared (q : Addr) (x : loan.shared q) :
    executable q ∨ (0x61f90 ≤ q.toNat ∧ q.toNat < 0x61f90+1304) ∨ 0x10048 ≤ q.toNat ∧ q.toNat < 0x10068 := by
  rcases x with p|n|l|c|e
  · exact .inr (.inl p)
  · exact .inr (.inr n)
  · change 0x41fc8 ≤ q.toNat ∧ q.toNat < 0x41fc8+6 at l
    left;unfold executable;omega
  · change 0x469d0+6266 ≤ q.toNat ∧ q.toNat < 0x469d0+6266+30 at c
    left;unfold executable;omega
  · exact .inl (decoder_text _ e)

theorem exclusive (q : Addr) (h : loan.exclusive q) :
    (0x60088 ≤ q.toNat ∧ q.toNat < 0x60088+1064) ∨
    (0xe0000-2640 ≤ q.toNat ∧ q.toNat < 0xe0000) := h

theorem separate (q : Addr) (h : loan.exclusive q) (l : loan.shared q) : False := by
  have b := exclusive q h
  have a := shared q l
  unfold executable at a
  omega

end Discv5.OnDatagram.RISCV64.Example
