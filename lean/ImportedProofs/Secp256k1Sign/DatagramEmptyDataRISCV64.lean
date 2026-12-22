import ImportedProofs.Secp256k1Sign.DatagramEmptyBoundaryRISCV64

namespace Discv5.OnDatagram.RISCV64.Example

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.UserRAM (total ordinary machine Board Backed machine_board machine_byte)
open Discv5.Reseed.RISCV64 (VirtualState PeerPlatform TranslatedMemory)
open Crypto.AES128CTR.RISCV64 (CtrRoutine literals)
open Crypto.Baseline (Region)

set_option maxRecDepth 55000
set_option maxHeartbeats 5800000

theorem index {b j : Nat} (fit : b+j < 2^64) :
    (BitVec.ofNat 64 b + BitVec.ofNat 64 j).toNat = b+j := by
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]

theorem valid : input.Valid :=
  ⟨Or.inr rfl,by decide +kernel⟩

theorem empty : reference input = none := by decide +kernel

theorem encoded : Encoded buffers input cpu.mem.read8 := by
  refine ⟨by decide +kernel,?_,?_,by decide +kernel⟩
  · have h : ∀ k : Fin 8, RecordBuild.Change.window cpu.mem.read8 (buffers.event+48) k.val =
        Action.littleByte (BitVec.ofNat 64 input.packet.size) k.val := by decide +kernel
    exact fun j hj => h ⟨j,hj⟩
  · intro j hj
    exact False.elim (Nat.not_lt_zero _ hj)

theorem source_low {q : Addr} (hit : source buffers input q) : q.toNat ≤ 0x90038 ∧
    (q.toNat < 0x60000 ∨ 0x70000 ≤ q.toNat) := by
  rcases hit with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
  · change j < 56 at hj
    have addr := index (b := 0x90000) (j := j) (by omega)
    change (buffers.event + BitVec.ofNat 64 j).toNat = _ at addr
    rw [addr]
    omega
  · have addr := index (b := 0x10048) (j := j) (by omega)
    change (buffers.state + 72 + BitVec.ofNat 64 j).toNat = _ at addr
    rw [addr]
    omega

theorem space : CopySpace buffers input id := by
  have loc (j : Nat) (hj : j < 65536) :
      (buffers.scratch + BitVec.ofNat 64 j).toNat = 0x60000 + j :=
    index (b := 0x60000) (j := j) (by omega)
  constructor
  · intro q hit j hj eq
    have h := (source_low hit).2
    change q = buffers.scratch + BitVec.ofNat 64 j at eq
    rw [eq,loc j hj] at h
    omega
  · intro x hx y hy eq
    have h := congrArg BitVec.toNat eq
    simp only [id,loc x hx,loc y hy] at h
    omega


theorem pointer : cpu.mem.read64 (buffers.scratch+8) = buffers.state := by decide +kernel

theorem away {q : Addr} (h : q.toNat ≤ 0x90038) :
    ∀ j < 104, q ≠ frameSP cpu + BitVec.ofNat 64 j := by
  intro j hj eq
  rw [eq] at h
  change (BitVec.ofNat 64 0xe0000 + BitVec.ofNat 64 j).toNat ≤ 0x90038 at h
  rw [index (by omega)] at h
  omega

theorem header (j : Nat) (hj : j < 32) :
    RecordChange.RISCV64.Outside cpu (buffers.scratch + BitVec.ofNat 64 j) := by
  apply away
  change (BitVec.ofNat 64 0x60000 + BitVec.ofNat 64 j).toNat ≤ 0x90038
  rw [index (by omega)]
  omega

def Text (s : CPU) := ∀ q, executable q → s.mem.read8 q = contents q

theorem entered_text : Text (toEndpoint .linuxNode cpu) := by
  intro q x
  obtain ⟨_,_,_,_,_,_,_,_,mem⟩ := entry_shape .linuxNode cpu
  have kept := RecordChange.RISCV64.preserved cpu q (away (le_trans x.2.le (by decide)))
  rw [(RecordChange.RISCV64.open_frame cpu).memory] at kept
  rw [mem]
  exact kept.trans (cpu_byte q (ordinary_text x))

theorem endpoint : MoveMapping flat placement (endpointSite .linuxNode cpu buffers) := by
  have ok : ∀ k : Fin 32, ordinary (buffers.event+16+BitVec.ofNat 64 k.val) ∧
      ordinary (buffers.scratch+32+BitVec.ofNat 64 k.val) := by
    unfold ordinary total
    decide +kernel
  exact ⟨fun j hj => ⟨(ok ⟨j,hj⟩).1,rfl⟩,fun j hj => ⟨(ok ⟨j,hj⟩).2,rfl⟩⟩

theorem payload : MoveMapping flat placement (payloadSite .linuxNode cpu buffers input) :=
  ⟨fun j hj => (Nat.not_lt_zero j hj).elim,fun j hj => (Nat.not_lt_zero j hj).elim⟩

theorem endpoint_text : TextApart runtime (endpointSite .linuxNode cpu buffers) := by
  intro q x j hj eq
  change q = buffers.scratch + 32 + BitVec.ofNat 64 j at eq
  subst q
  have notX : ∀ k : Fin 32,
      (cpu.mem.perm (buffers.scratch+32+BitVec.ofNat 64 k.val)).x = false := by decide +kernel
  exact Bool.false_ne_true ((notX ⟨j,hj⟩).symm.trans x)

theorem payload_text : TextApart runtime (payloadSite .linuxNode cpu buffers input) :=
  fun _ _ j hj => (Nat.not_lt_zero j hj).elim

end Discv5.OnDatagram.RISCV64.Example
