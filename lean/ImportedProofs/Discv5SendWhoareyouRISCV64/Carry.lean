import ImportedProofs.Discv5SendWhoareyouRISCV64.SendTail
import ImportedProofs.Discv5ReseedRISCV64.Slots

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.SendPacket.RISCV64
open Discv5.Action.RISCV64 (bufferLoan capacity used available)
open Discv5.RISCV64.LinuxRAM

set_option maxRecDepth 16000
set_option maxHeartbeats 950000

open Discv5.Baseline (Region)
open Discv5.Action.RISCV64 (buffer argScratch)
open Discv5.Bucket.RISCV64 (stackPointer savedGpr)
open Discv5.LogDistance.RISCV64 (link)

open Crypto.ARM64.Imported (read8_write64_outside_ne read8_of_cell)
open Crypto.Keccak256 (byteLength)

attribute [local irreducible] Arm64.Memory.write64 Arm64.Memory.read64 Fragment.run

def lowerStack (s : CPU) : Region := slice (privateStack s) 0 1488
def UnchangedByLists (s : CPU) (a : Addr) : Prop :=
  ¬(scratch s).Contains a ∨ (pointerSlot s).Contains a

structure Carried (s t : CPU) (layout : TranslatedMemory) : Prop where
  sp : t.reg 2#5 = s.reg 2#5 - 112#64
  bytes : ∀ a, layout.observed a → ¬(lowerStack s).Contains a → UnchangedByLists s a →
    t.mem.read8 a = (savedMemory s).read8 a
  eager : ∀ a, (callerFrame s).Contains a → s.mem.isLazyFree a = false → t.mem.isLazyFree a = false

theorem list_misses {s : CPU} {a : Addr} {off width : Nat}
    (ctx : (scratch s).Valid) (later : 24 ≤ off) (inside : off + width ≤ 65536)
    (positive : 0 < width) (away : UnchangedByLists s a) :
    ¬(slice (scratch s) off width).Contains a := by
  intro hit
  rcases away with outside | ptr
  · exact outside ((slice_within ctx inside positive).2 a hit)
  · have left := slice_base ctx (offset := 16) (bytes := 8) (by change _ ≤ 65536; decide) (by decide)
    have right := slice_base ctx inside positive
    change _ ∧ a.toNat < (slice (scratch s) 16 8).base.toNat + 8 at ptr
    change (slice (scratch s) off width).base.toNat ≤ a.toNat ∧ _ at hit
    omega

theorem copy_misses {s : CPU} {a : Addr} (ctx : (scratch s).Valid)
    (away : UnchangedByLists s a) (seg : CopySegment) :
    ¬(seg.target s).Contains a := by
  cases seg <;> apply list_misses ctx _ _ _ away <;> decide

theorem save_at_slot (s : CPU) (u : Reg × Nat) (hu : u ∈ saveLocations) :
    (savedMemory s).read64 (s.reg 2#5 - 112#64 + BitVec.ofNat 64 u.2) = s.reg u.1 := by
  apply read_wordFold _ _ _ _ _ hu
  have sep : ∀ x ∈ saveLocations, ∀ y ∈ saveLocations, y ≠ x → ∀ i j : Fin 8,
      BitVec.ofNat 64 x.2 + BitVec.ofNat 64 i.val ≠
        BitVec.ofNat 64 y.2 + BitVec.ofNat 64 j.val := by decide +kernel
  exact sep u hu

theorem save_outside {s : CPU} {a : Addr} (valid : (callerFrame s).Valid)
    (outside : ¬(callerFrame s).Contains a) :
    (savedMemory s).read8 a = s.mem.read8 a := by
  have all : ∀ u ∈ saveLocations, u.2 + 8 ≤ 112 := by decide +kernel
  have loop (xs : List (Reg × Nat)) (m : Arm64.Memory) (ok : ∀ u ∈ xs, u.2 + 8 ≤ 112) :
      (xs.foldl (wordFold (s.reg 2#5 - 112#64) s.reg) m).read8 a = m.read8 a := by
    induction xs generalizing m with
    | nil => rfl
    | cons u tail ih =>
      rw [List.foldl_cons, ih _ (fun v hv => ok v (List.mem_cons_of_mem _ hv))]
      have room := ok u List.mem_cons_self
      apply read8_write64_outside_ne
      intro i eq
      apply outside
      rw [eq, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact region_byte valid (i := u.2 + i.val) (by change _ < 112; omega)
  exact loop _ _ all

theorem header_after_save {s : CPU} {a : Addr} (ctx : (scratch s).Valid)
    (away : UnchangedByLists s a) :
    (Fragment.header.run s).mem.read8 a = (savedMemory s).read8 a := by
  let work := s.reg 10#5 + 11016#64
  have miss (m : Arm64.Memory) (off : Nat) (v : Addr) (bound : off ≤ 96) :
      (m.write64 (work + BitVec.ofNat 64 off) v).read8 a = m.read8 a := by
    apply read8_write64_outside_ne
    intro i eq
    apply list_misses ctx (off := 11016) (width := 104) (by decide) (by decide) (by decide) away
    have part := (slice_within ctx (offset := 11016) (bytes := 104)
      (by change _ ≤ 65536; decide) (by decide)).1
    rw [eq, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact region_byte part (i := off + i.val) (by change _ < 104; omega)
  rw [header_bytes]
  change (((((((savedMemory s).write64 (work + 16#64) 47#64).write64 work 72#64).write64
    (work + 8#64) 24#64).write64 (work + 96#64) 0).write64
    (work + 80#64) 72#64).write64 (work + 88#64) 24#64).read8 a = _
  have miss0 (m : Arm64.Memory) (v : Addr) : (m.write64 work v).read8 a = m.read8 a := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using miss m 0 v (by decide)
  rw [miss _ 88 _ (by decide), miss _ 80 _ (by decide), miss _ 96 _ (by decide),
    miss _ 8 _ (by decide), miss0, miss _ 16 _ (by decide)]

end Discv5.SendWhoareyou.RISCV64
