import ImportedProofs.Secp256k1Sign.DatagramEmptyImagesX86_64

namespace Discv5.OnDatagram.X86_64.Example

open X86
open Discv5.Copy.X86_64 (Grants Completed Entry Observation)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_outside frame_saved_memory store64_outside)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.AES128CTR.X86_64 (CtrRoutine literals)
open Crypto.Baseline (Region Authority)
open Discv5.Baseline (Address)

set_option maxHeartbeats 6200000
set_option maxRecDepth 56000

open Discv5.PacketDecode.X86_64 (Program packetRegion nodeIdRegion returnRegion
  headerRegion stackRegion DatagramLoader)
open Crypto.AES128CTR.X86_64 (literalRegion)


def executable (q : Address) := decoder.executable q ∨ q = 0x234414

def loan : Crypto.Baseline.BorrowScope where
  shared q := (⟨0x61f90,1304⟩ : Region).Contains q ∨ (⟨0x10048,32⟩ : Region).Contains q ∨
    (⟨0xe0008,8⟩ : Region).Contains q ∨ decoder.protocol.Contains q ∨
    (literalRegion decoder.ctr).Contains q ∨ executable q
  exclusive q := (⟨0x60088,1064⟩ : Region).Contains q ∨ (⟨0xdf618,2544⟩ : Region).Contains q

def child : Authority := ⟨loan.protected,loan.exclusive,executable⟩

theorem Mounted.scope {v : Cpu} (h : Mounted v) :
    decoder.scope v input.inbound.size = loan := by
  unfold Program.scope
  rw [packetRegion,nodeIdRegion,headerRegion,stackRegion,returnRegion,h.src,h.node,h.out,h.link,h.top]
  rfl

theorem exec_range {q : Address} (e : decoder.executable q) :
    1048576 ≤ q.toNat ∧ q.toNat < 0x238000 ∧ (q.toNat < 0x2314f0 ∨ 0x236280 ≤ q.toNat) := by
  rcases e with a|b|c|⟨k,j,hj,rfl⟩
  · change 0x230e50 ≤ q.toNat ∧ q.toNat < 0x230e50+759 at a
    omega
  · change 0x230410 ≤ q.toNat ∧ q.toNat < 0x230410+9 at b
    omega
  · change 0x2304a0 ≤ q.toNat ∧ q.toNat < 0x2304a0+26 at c
    omega
  · obtain ⟨eq,small⟩ := ctr_index k hj
    omega

theorem executable_range {q : Address} (e : executable q) :
    1048576 ≤ q.toNat ∧ q.toNat < 0x238000 := by
  rcases e with h|rfl
  · exact ⟨(exec_range h).1,(exec_range h).2.1⟩
  · decide

theorem owned {q : Address} (h : loan.exclusive q) :
    (0x60088 ≤ q.toNat ∧ q.toNat < 0x60088+1064) ∨
    (0xdf618 ≤ q.toNat ∧ q.toNat < 0xe0008) := h

theorem shared {q : Address} (h : loan.shared q) :
    q.toNat < 0x238000 ∧ ¬loan.exclusive q := by
  suffices q.toNat < 0x238000 ∧ (q.toNat < 0x60088 ∨
      (0x61f90 ≤ q.toNat ∧ q.toNat < 0xdf618) ∨ 0xe0008 ≤ q.toNat) from
    ⟨this.1,fun e => by have := owned e;omega⟩
  rcases h with a|b|c|d|e|f
  · change 0x61f90 ≤ q.toNat ∧ q.toNat < 0x61f90+1304 at a
    omega
  · change 0x10048 ≤ q.toNat ∧ q.toNat < 0x10048+32 at b
    omega
  · change 0xe0008 ≤ q.toNat ∧ q.toNat < 0xe0008+8 at c
    omega
  · change 0x2314f0 ≤ q.toNat ∧ q.toNat < 0x2314f0+6 at d
    omega
  · change 0x236280+6328 ≤ q.toNat ∧ q.toNat < 0x236280+6328+168 at e
    omega
  · have := executable_range f
    omega

end Discv5.OnDatagram.X86_64.Example
