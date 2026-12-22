import ImportedProofs.Secp256k1Sign.DatagramEmptyMemoryX86_64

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

theorem content : Encoded buffers input contents := by
  refine ⟨by decide +kernel,?_,?_,by decide +kernel⟩
  · have h : ∀ k : Fin 8, RecordBuild.Change.window contents (buffers.event+48) k.val =
        Action.littleByte (BitVec.ofNat 64 input.packet.size) k.val := by decide +kernel
    exact fun j hj => h ⟨j,hj⟩
  · intro j hj
    exact False.elim (Nat.not_lt_zero _ hj)


theorem encoded : Encoded buffers input ram.read :=
  content.transfer fun q hit => stored_low (lt_of_le_of_lt (source_low hit).1 (by decide))

theorem pointer : (byteView cpu.mem).read64 (buffers.scratch+8) = buffers.state := by
  have small : ∀ j : Fin 8, let q := buffers.scratch+8+BitVec.ofNat 64 j.val
      q.toNat < 1048576 ∧ contents q = Action.littleByte buffers.state j.val := by decide +kernel
  exact read64_from_bytes _ _ _ fun j => (stored_low (small j).1).trans (small j).2

theorem off {q : Address} (h : q.toNat ≤ 0x90038 ∨ 1048576 ≤ q.toNat) :
    48 ≤ (q - savedBase cpu).toNat ∧ 8 ≤ (q - (cpu.regs.rsp - 64)).toNat := by
  rw [BitVec.toNat_sub,BitVec.toNat_sub]
  change 48 ≤ (2^64-0xe0018+q.toNat)%2^64 ∧ 8 ≤ (2^64-0xe0008+q.toNat)%2^64
  omega

theorem header : HeaderSpace buffers cpu := by
  intro j hj
  apply off
  left
  change (BitVec.ofNat 64 0x60000 + BitVec.ofNat 64 j).toNat ≤ 0x90038
  rw [index (by omega)]
  omega

theorem low {q : Address} (h : source buffers input q ∨ retained buffers q) :
    q.toNat ≤ 0x90038 := by
  rcases h with src|⟨j,rfl,hj⟩
  · exact (source_low src).1
  · change (BitVec.ofNat 64 0x60000 + BitVec.ofNat 64 j).toNat ≤ 0x90038
    rw [index (by omega)]
    omega

def Resident (m : Mem) := ∀ q : Address, 0x230000 ≤ q.toNat → q.toNat < 0x238000 →
    m.read q = contents q

theorem placed : Resident ram := by
  intro q lo hi
  apply stored
  left
  apply List.mem_append.mpr
  right
  apply List.mem_map.mpr
  refine ⟨q.toNat-0x230000,List.mem_range.mpr (by omega),?_⟩
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofNat 64 0x230000 + BitVec.ofNat 64 (q.toNat-0x230000)).toNat = _
  rw [index (by omega)]
  omega

end Discv5.OnDatagram.X86_64.Example
