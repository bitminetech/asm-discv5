import ImportedProofs.Discv5SendWhoareyouRISCV64.SendEntry

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.SendPacket.RISCV64
open Discv5.Action.RISCV64 (bufferLoan capacity used available)
open Discv5.RISCV64.LinuxRAM

set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

open Discv5.Baseline (Region)
open Discv5.Action.RISCV64 (buffer argScratch)
open Discv5.Bucket.RISCV64 (stackPointer savedGpr)
open Discv5.LogDistance.RISCV64 (link)

open Crypto.Keccak256 (byteLength)

/-- The caller's text and spills cannot share physical backing with the
    queue or the part of the stack loan used by the nested call. -/
def QueueIsolation (binary : Binary) (base : Addr) (s : CPU) (actual : Nat)
    (layout : TranslatedMemory) : Prop :=
  ∀ a, ((∃ i < byteLength binary.chunks, a = base + BitVec.ofNat 64 i) ∨
      (callerFrame s).Contains a) →
    ∀ b, ((privateStack s).Contains b ∧ b.toNat < (callerFrame s).base.toNat ∨
      (queueRegion s actual).Contains b) → layout.backing b ≠ layout.backing a

variable {binary : Binary} {base : Addr} {s current : CPU} {p : Placement} {actual : Nat}
    {layout : TranslatedMemory} {child entered : RegisterMachine} {challenge : Challenge}

theorem protected_after_queue (space : QueueSpace binary base s layout p actual)
    (isolate : QueueIsolation binary base s actual layout)
    (entry : Entry p actual child (Callee.sendPacket.target binary base))
    (ptr : QueuePointers s child) (q : QueueStateAtCall s actual p child)
    (len : packetLength p child = 63) (a : Addr)
    (hit : (∃ i < byteLength binary.chunks, a = base + BitVec.ofNat 64 i) ∨
      (callerFrame s).Contains a) :
    ¬privatePhysical p child (layout.backing a) ∧
      (120 ≤ available p child → ¬outputPhysical p child (layout.backing a)) := by
  constructor
  · rintro ⟨b, inside, phys⟩
    exact isolate a hit b (.inl (ptr.stack_inside space.lower inside)) ((space.mapping b).symm.trans phys)
  · rintro room ⟨b, written, phys⟩
    have fits : Fits p child := by
      rw [Fits, len, show SendPacket.length 63 = 120 by decide]
      exact room
    have inside := action_in_buffer entry fits written
    rw [q.region] at inside
    exact isolate a hit b (.inr inside) ((space.mapping b).symm.trans phys)

theorem spill_inside (lower : 1600 ≤ (s.reg 2#5).toNat)
    (sp : current.reg 2#5 = s.reg 2#5 - 112#64)
    (u : Reg × Nat) (member : u ∈ saveLocations) (i : Nat) (hi : i < 8) :
    (callerFrame s).Contains (current.reg 2#5 + BitVec.ofNat 64 u.2 + BitVec.ofNat 64 i) := by
  have bound : ∀ x ∈ saveLocations, x.2 + 8 ≤ 112 := by decide +kernel
  have slot := bound u member
  have valid : (callerFrame s).Valid := by
    change (s.reg 2#5 - 112#64).toNat + 112 ≤ 2^64
    rw [BitVec.toNat_sub, show (112#64).toNat = 112 from rfl]
    omega
  rw [sp, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact region_byte valid (i := u.2 + i) (by change _ < 112; omega)

structure SpillState (s current : CPU) : Prop where
  sp : current.reg 2#5 = s.reg 2#5 - 112#64
  data : ∀ u ∈ saveLocations, current.mem.read64 (current.reg 2#5 + BitVec.ofNat 64 u.2) = s.reg u.1
  readable : ∀ u ∈ saveLocations, current.mem.canRead (current.reg 2#5 + BitVec.ofNat 64 u.2) 8 = true

theorem SpillState.link (spills : SpillState s current) (call : Callee) (binary : Binary)
    (base : Addr) : SpillState s (call.enter binary base current) := by
  have sp := call.non_link_reg binary base current 2#5 (by decide)
  have mem : (call.enter binary base current).mem = current.mem := rfl
  refine ⟨sp.trans spills.sp, ?_, ?_⟩
  · intro u hu
    rw [mem, sp]
    exact spills.data u hu
  · intro u hu
    rw [mem, sp]
    exact spills.readable u hu

theorem SpillState.aligned (spills : SpillState s current)
    (space : QueueSpace binary base s layout p actual) : (current.reg 2#5).toNat % 16 = 0 := by
  have align := space.align
  have lower := space.lower
  rw [spills.sp, BitVec.toNat_sub, show (112#64).toNat = 112 from rfl]
  omega

end Discv5.SendWhoareyou.RISCV64
