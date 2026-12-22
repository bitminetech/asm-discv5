import ImportedProofs.Discv5ReseedRISCV64.LinuxMemory
import Proofs.Discv5ENREndpointRISCV64Memory
import Models.RISCV64RAMFrame

namespace Discv5.Reseed.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.ENREndpoint.RISCV64 (writeRAM writeRAM_outside)
open Discv5.RISCV64.LinuxRAM (RAMFrame ReadAt OrdinaryRead)
open Sail.ConcurrencyInterfaceV1
open Discv5.StoreBE.RISCV64 (patchRAM)

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

structure TranslatedMemory where
  backing : Addr → Addr
  observed : Addr → Prop
  owned : Addr → Prop

def TranslatedMemory.Agrees (view : TranslatedMemory) (m : RegisterMachine) (mem : Memory) : Prop :=
  ∀ a, view.observed a → (m.mem[(view.backing a).toNat]?).getD 0 = mem.read8 a

/-- A read is granted at the exact ordinary backing of all observed bytes. -/
structure VirtualRead (view : TranslatedMemory) (m : RegisterMachine)
    (mem : Memory) (address : Addr) (width : Nat)
    (access : MemoryAccessType mem_payload) : Prop where
  atBacking : ReadAt (readView mem view.observed view.observed) m address (view.backing address) width access
  observedBytes : ∀ i < width, view.observed (address + BitVec.ofNat 64 i)
  consecutive : ∀ i < width, view.backing (address + BitVec.ofNat 64 i) =
    view.backing address + BitVec.ofNat 64 i

theorem VirtualRead.ordinary {view : TranslatedMemory} {m : RegisterMachine}
    {mem : Memory} {address : Addr} {width : Nat} {access : MemoryAccessType mem_payload}
    (grant : VirtualRead view m mem address width access) :
    OrdinaryRead (readView mem view.observed view.observed) m address width access :=
  grant.atBacking.ordinary

/-- Stores follow the placement's physical RAM map byte for byte. A writable
span cannot alias a different address observed by the call. Reads may alias
one another. -/
structure TranslatedMemory.StoreSpan (view : TranslatedMemory) (virtual physical : Addr) (width : Nat) : Prop where
  observedBytes : ∀ i < width, view.observed (virtual + BitVec.ofNat 64 i)
  ownedBytes : ∀ i < width, view.owned (physical + BitVec.ofNat 64 i)
  consecutive : ∀ i < width, view.backing (virtual + BitVec.ofNat 64 i) = physical + BitVec.ofNat 64 i
  exclusive : ∀ i < width, ∀ q, view.observed q →
    view.backing q = physical + BitVec.ofNat 64 i → q = virtual + BitVec.ofNat 64 i

private theorem writeViewByte (layout : TranslatedMemory)
    (initial : Std.ExtHashMap Nat (BitVec 8)) (mem : Memory)
    (agree : ∀ a, layout.observed a → (initial[(layout.backing a).toNat]?).getD 0 = mem.read8 a)
    (virtual physical : Addr) (value : BitVec 8)
    (address : layout.backing virtual = physical)
    (exclusive : ∀ q, layout.observed q → layout.backing q = physical → q = virtual) :
    ∀ q, layout.observed q →
    ((initial.insert physical.toNat value)[(layout.backing q).toNat]?).getD 0 =
      (mem.write8 virtual value).read8 q := by
  intro q known
  by_cases same : q = virtual
  · subst q
    simp [address, Arm64.Memory.write8, Arm64.Memory.read8]
  · have disjoint : physical.toNat ≠ (layout.backing q).toNat := by
      intro equalBacking
      exact same (exclusive q known (BitVec.eq_of_toNat_eq equalBacking.symm))
    simpa [Std.ExtHashMap.getElem?_insert, beq_iff_eq, disjoint, Arm64.Memory.write8,
      Arm64.Memory.read8, same] using agree q known

private theorem writeViewList (layout : TranslatedMemory)
    (m : RegisterMachine) (mem : Memory) (agree : layout.Agrees m mem)
    (virtual physical : Addr) (width : Nat) (bytes : BitVec (8 * width))
    (span : layout.StoreSpan virtual physical width) :
    layout.Agrees (writeRAM m physical width bytes)
      ((List.range width).foldl
        (fun memory i => memory.write8 (virtual + BitVec.ofNat 64 i) ((bytes >>> (8 * i)).setWidth 8)) mem) := by
  let virtualWrite (memory : Memory) (i : Nat) :=
    memory.write8 (virtual + BitVec.ofNat 64 i) ((bytes >>> (8 * i)).setWidth 8)
  let physicalWrite (memory : Std.ExtHashMap Nat (BitVec 8)) (i : Nat) :=
    memory.insert (physical + BitVec.ofNat 64 i).toNat ((bytes >>> (8 * i)).setWidth 8)
  change ∀ q, layout.observed q →
    (((List.range width).foldl physicalWrite m.mem)[(layout.backing q).toNat]?).getD 0 =
    ((List.range width).foldl virtualWrite mem).read8 q
  have fold (indices : List Nat) (within : ∀ i ∈ indices, i < width)
      (ram : Std.ExtHashMap Nat (BitVec 8)) (before : Memory)
      (view : ∀ q, layout.observed q → (ram[(layout.backing q).toNat]?).getD 0 = before.read8 q) :
      ∀ q, layout.observed q →
        ((indices.foldl physicalWrite ram)[(layout.backing q).toNat]?).getD 0 =
          (indices.foldl virtualWrite before).read8 q := by
    induction indices generalizing ram before with
    | nil => exact view
    | cons i rest ih =>
      have bound := within i List.mem_cons_self
      exact ih (fun j hj => within j (List.mem_cons_of_mem _ hj)) _ _
        (writeViewByte layout ram before view _ _ _ (span.consecutive i bound) (span.exclusive i bound))
  exact fold _ (fun i h => List.mem_range.mp h) _ _ agree

theorem NativeWrite.agrees (layout : TranslatedMemory)
    (m : RegisterMachine) (mem : Memory) (agree : layout.Agrees m mem)
    (virtual physical : Addr) (w : Width) (value : Addr)
    (span : layout.StoreSpan virtual physical w.bytes) :
    layout.Agrees (NativeWrite m physical value w) (w.store mem virtual value) := by
  cases w
  · simpa [NativeWrite, Width.store, writeRAM, patchRAM, Nat.mod_eq_of_lt physical.isLt] using
      writeViewList layout m mem agree virtual physical 1 (value.setWidth 8) span
  · have same : ((List.range 4).foldl (fun memory i =>
        memory.write8 (virtual + BitVec.ofNat 64 i)
          (((value.setWidth 32 : BitVec 32) >>> (8 * i)).setWidth 8)) mem) =
        mem.write32 virtual (value.setWidth 32) := by
      rw [show List.range 4 = [0,1,2,3] by decide +kernel]

      simp [Arm64.Memory.write32, ← BitVec.setWidth_ushiftRight_eq_extractLsb]
    rw [Width.store, ← same]
    exact writeViewList layout m mem agree virtual physical 4 (value.setWidth 32) span
  · have same : ((List.range 8).foldl (fun memory i =>
        memory.write8 (virtual + BitVec.ofNat 64 i) ((value >>> (8 * i)).setWidth 8)) mem) =
        mem.write64 virtual value := by
      rw [show List.range 8 = [0,1,2,3,4,5,6,7] by decide +kernel]
      simp [Arm64.Memory.write64, ← BitVec.setWidth_ushiftRight_eq_extractLsb]
    rw [Width.store, ← same]
    exact writeViewList layout m mem agree virtual physical 8 value span

theorem NativeWrite.frame (layout : TranslatedMemory) (m : RegisterMachine)
    (virtual physical : Addr) (w : Width) (value : Addr)
    (span : layout.StoreSpan virtual physical w.bytes) :
    RAMFrame layout.owned m (NativeWrite m physical value w) := by
  constructor
  case present =>
    intro p h
    cases w
    · exact (RAMFrame.insert (s := m) (a := physical) (ordinary := fun _ => True)
        trivial (value.setWidth 8)).present p h
    · exact ENREndpoint.RISCV64.writeRAM_present m physical 4 (value.setWidth 32) p h
    · exact ENREndpoint.RISCV64.writeRAM_present m physical 8 value p h
  intro p kept
  have outside : ∀ i < w.bytes, p ≠ physical + BitVec.ofNat 64 i :=
    fun i h same => kept (same ▸ span.ownedBytes i h)
  cases w
  · simpa [NativeWrite, writeRAM, patchRAM, Nat.mod_eq_of_lt physical.isLt] using
      writeRAM_outside m physical p 1 (value.setWidth 8) outside
  · exact writeRAM_outside m physical p 4 (value.setWidth 32) outside
  · exact writeRAM_outside m physical p 8 value outside

end Discv5.Reseed.RISCV64
