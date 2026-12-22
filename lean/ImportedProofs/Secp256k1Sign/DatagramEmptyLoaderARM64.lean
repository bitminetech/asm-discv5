import ImportedProofs.Secp256k1Sign.DatagramEmptyRegionsARM64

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

variable {v : State}

theorem format (r : Resident v.mem) (j : Fin 6) :
    v.mem.read8 (0x23ebe0 + protocolOffset + BitVec.ofNat 64 j.val) = protocolBytes[j.val]! := by
  have hs : ∀ k : Fin 6, let q := 0x23ebe0 + protocolOffset + BitVec.ofNat 64 k.val
      1048576 ≤ q.toNat ∧ ram.read8 q = protocolBytes[k.val]! := by decide +kernel
  exact Eq.trans (by apply read8_of_cell;exact r.code _ (hs j).1) (hs j).2

theorem loader (m : Mounted v) : DatagramLoader 0x23ebe0 decoder.copy decoder.ctr
    decoder.loadBE decoder.calls v input.inbound := by
  have r := m.resident
  refine ⟨linked,r.loaded .decode,r.loaded .move,r.loaded .load,?_,?_,r.loaded .literal,
    format r,⟨by unfold Region.Valid;decide +kernel,fun q _ => r.read q 1⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    exclusive m,?_⟩
  · intro k
    exact separate (Or.inr (le_trans (by decide +kernel) (above k)))
  · intro k
    cases k with
    | wrapper => exact r.loaded .wrapper
    | expand => exact r.loaded .expand
    | xor => exact r.loaded .xor
    | encrypt => exact r.loaded .encrypt
    | bitslice => exact r.loaded .bitslice
    | sbox => exact r.loaded .sbox
    | mix => exact r.loaded .mix
  · rw [m.top];decide
  · rw [m.top];decide
  · intro x hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl
    · rw [m.src];decide
    · rw [m.node];decide
    · rw [m.out];decide
  · rw [m.link];decide
  · rw [m.link]
    intro hit
    exact (by decide +kernel : ¬((0x24259c#64).toNat < 0x242510 ∨
      0x244310 ≤ (0x24259c#64).toNat)) (high_image hit).2
  · exact ⟨by unfold Region.Valid;rw [inputBuffer,m.src];decide +kernel,fun q _ => r.read q 1⟩
  · exact ⟨by unfold Region.Valid;rw [nodeIdBuffer,m.node];decide +kernel,fun q _ => r.read q 1⟩
  · exact writable m (by rw [headerBuffer,m.out];decide +kernel)
  · exact writable m (by rw [stackBuffer,m.top];decide +kernel)
  · exact separate (by rw [headerBuffer,stackBuffer,m.out,m.top];decide +kernel)

end Discv5.OnDatagram.ARM64.Example
