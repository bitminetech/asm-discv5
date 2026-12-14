import ImportedProofs.Discv5ChallengeNew.RISCV64.DrawRun
import ImportedProofs.Discv5ChallengeNew.RISCV64.IdentityRun

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Baseline (Region)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.NodeFind.RISCV64
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerWrite Populated present_of_view)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement} {linked : LinkedImage}
  {s current : CPU} {initial m : RegisterMachine}
open Discv5.Reseed.RISCV64 (SamePermission KeepsEager NativeEffects)
open Discv5.LogDistance.RISCV64 (Site)

open Discv5.Model.ByteEqual.RISCV64 (region_contains_offset)
open Discv5.Reseed.RISCV64 (read64_of_bytes)
variable {t : CPU} {offset width : Nat}

structure SlotWrite (s current t : CPU) (offset width : Nat) : Prop where
  bound : offset + width ≤ 135
  outside : ∀ a, ¬(part s offset width).Contains a → t.mem.read8 a = current.mem.read8 a

theorem SlotWrite.held (write : SlotWrite s current t offset width)
    (entry : Entry layout ordinary p linked s initial) {a : Addr} (away : ¬ (slot s).Contains a) :
    t.mem.read8 a = current.mem.read8 a :=
  write.outside a (fun h => away (part_inside entry.slotFits write.bound h))

theorem SlotWrite.unchanged (write : SlotWrite s current t offset width)
    (entry : Entry layout ordinary p linked s initial) (i : Nat) (bound : i < 136)
    (miss : i < offset ∨ offset + width ≤ i) :
    t.mem.read8 (cell s i) = current.mem.read8 (cell s i) := by
  have fit := write.bound
  apply write.outside
  rw [part_contains entry.slotFits (by omega) bound]
  omega

theorem SlotWrite.counter (write : SlotWrite s current t offset width)
    (entry : Entry layout ordinary p linked s initial) :
    t.mem.read64 (cpuRoot s + 144#64) = current.mem.read64 (cpuRoot s + 144#64) := by
  apply read64_of_bytes
  intro i
  exact write.held entry (fun h => (tail_frames entry).2.2.1 _ h
    (region_contains_offset _ entry.counterFits i.val i.isLt))

theorem SlotWrite.saved (write : SlotWrite s current t offset width)
    (entry : Entry layout ordinary p linked s initial) (before : SavedFrame s current) : SavedFrame s t := by
  intro a h
  have stack := (stack_geometry entry.stackDepth entry.stackAligned).2.2.2 a h
  exact (write.held entry ((tail_frames entry).1 _ stack)).trans (before a h)

theorem SlotWrite.readOnly (write : SlotWrite s current t offset width)
    (entry : Entry layout ordinary p linked s initial) (a : Addr) (loan : InLoans (readLoans linked s) a) :
    t.mem.read8 a = current.mem.read8 a :=
  write.held entry (fun h => entry.separated a ⟨slot s, by simp [writeLoans], h⟩ loan)

theorem SlotWrite.enter (write : SlotWrite s current t offset width) (linked : LinkedImage) (i : Fin 8) :
    SlotWrite s current (enteredState linked i t) offset width :=
  ⟨write.bound, write.outside⟩

theorem cell_granted (entry : Entry layout ordinary p linked s initial) {i : Nat} (bound : i < 136) :
    InLoans (writeLoans s) (cell s i) :=
  ⟨slot s, by simp [writeLoans], cell_in entry.slotFits bound⟩

theorem byte_granted (entry : Entry layout ordinary p linked s initial)
    (resources : StageResources linked s current) {i : Nat} (bound : i < 136) :
    (Crypto.RISCV64.Access.write (cell s i) .byte).permitted current.mem = true := by
  apply updated_access entry resources _ _ (Nat.mod_one _)
  intro j hj
  change j < 1 at hj
  rw [show j = 0 by omega, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  exact cell_granted entry bound

theorem locals_after {t : CPU} (before : Locals s current)
    (sp : t.reg 2 = current.reg 2) (dst : t.reg 9 = current.reg 9)
    (root : t.reg 19 = current.reg 19) (temp : t.reg 20 = current.reg 20)
    (ctx : t.reg 26 = current.reg 26) : Locals s t :=
  ⟨sp.trans before.sp, dst.trans before.dst, root.trans before.root, temp.trans before.temp,
    ctx.trans before.ctx⟩

end Discv5.ChallengeNew.RISCV64
