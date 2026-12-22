import ImportedProofs.Secp256k1Sign.DatagramEmptyPlatformRISCV64

namespace Discv5.OnDatagram.RISCV64.Example

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.UserRAM (total ordinary machine Board Backed machine_board machine_byte)
open Discv5.Reseed.RISCV64 (VirtualState PeerPlatform TranslatedMemory)
open Crypto.AES128CTR.RISCV64 (CtrRoutine literals)
open Crypto.Baseline (Region)

set_option maxRecDepth 55000
set_option maxHeartbeats 5800000

open Discv5.PacketDecode.RISCV64 (Timeline ticks budget stackBuffer)
open Discv5.Reseed.RISCV64 (PeerWrite)

def place : Bucket.RISCV64.Placement := ⟨id,executable,ordinary,writable,ordinary⟩

def plan : Timeline decoder.layout decoder.ordinary := fun _ => none

theorem absent (p : PeerWrite decoder.layout decoder.ordinary) (start count : Nat) :
    some p ∉ ticks plan start count := by
  induction count generalizing start with
  | zero => simp [ticks]
  | succ n ih => simp only [ticks,List.mem_cons];exact fun h => h.elim (by simp [plan]) (ih _)

theorem protected_text : TextProtection runtime decoder plan := by
  refine ⟨rfl,?_,fun _ _ w hw => (absent w _ _ hw).elim⟩
  intro j hj owned
  have b := exclusive (cpu.pc+BitVec.ofNat 64 j) owned
  change j < 224 at hj
  have hi := addr j hj
  omega

theorem low {p : Addr} (h : retained buffers p) : p.toNat < 0x70000 := by
  obtain ⟨j,rfl,w⟩ := h
  change (BitVec.ofNat 64 0x60000 + BitVec.ofNat 64 j).toNat < 0x70000
  rw [index (by omega)]
  omega

theorem frame (j : Nat) (hj : j < 104) :
    let q := frameSP runtime.initial+BitVec.ofNat 64 j
    OutsideCopies buffers flat.backing q ∧ Frozen flat decoder plan q ∧
      ∀ k < 24, q ≠ buffers.scratch+5472+BitVec.ofNat 64 k := by
  let q := frameSP runtime.initial+BitVec.ofNat 64 j
  have pos : q.toNat = 0xe0000+j := index (b := 0xe0000) (j := j) (by omega)
  refine ⟨?_,⟨?_,fun w hw => (absent w _ _ hw).elim⟩,?_⟩
  · intro p hp eq
    have h := low hp
    change q = p at eq
    rw [← eq] at h
    omega
  · intro h
    have b := exclusive q h
    omega
  · intro k hk eq
    have too : q.toNat = 0x60000+5472+k := by
      rw [show q = _ from eq]
      exact index (b := 0x60000+5472) (j := k) (by omega)
    omega

theorem mapped : HandlerMapping flat place buffers := by
  intro j hj
  refine ⟨?_,rfl⟩
  change (BitVec.ofNat 64 0x60000 + BitVec.ofNat 64 j).toNat < 4194304
  rw [index (by omega)]
  omega

theorem continuation {s : CPU} {v : RegisterMachine}
    (a : Landing decoder runtime.link runtime.initial.pc (frameSP runtime.initial) buffers input s v)
    (h : Running runtime v s) (p : Mounted s) : Continuation flat a plan := by
  refine ⟨h.mapped,⟨by unfold Region.Valid;decide +kernel,?_⟩,?_,?_,
    fun _ _ _ _ eq => eq,fun _ _ w hw => (absent w _ _ hw).elim⟩
  · unfold stackBuffer
    rw [p.top]
    intro q hq
    change (0x60000 ≤ q.toNat ∧ q.toNat < 0x70000) ∧
      (0xe0000-2640 ≤ q.toNat ∧ q.toNat < 0xe0000) at hq
    omega
  · exact fun _ hq => ⟨lt_trans (low hq) (by decide : 0x70000 < total),rfl⟩
  · intro j hj
    refine ⟨?_,rfl⟩
    change (BitVec.ofNat 64 0x60088 + BitVec.ofNat 64 j).toNat < 4194304
    rw [index (by omega)]
    omega

end Discv5.OnDatagram.RISCV64.Example
