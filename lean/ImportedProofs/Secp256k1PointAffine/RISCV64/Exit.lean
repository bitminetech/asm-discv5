import ImportedProofs.Secp256k1PointAffine.RISCV64.EntryGrants

namespace Discv5.Imported.Secp256k1PointAffine.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Loaded Replay fragment_replay)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (execute observations)
open Crypto.P256.ModPow.RISCV64 (unspill unspill_effect unspill_data)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlot_mem frameSlot_index FrameSlot.address restoredFrame
  restoredFrame_sp restoredFrame_slot restoredFrame_pc restoredFrame_memory aligned_link)

def finished (s : CPU) : CPU := execute leave s

theorem leave_run (s : CPU) : finished s = restoredFrame .entry s := unspill_effect s

theorem leave_replay {base : Addr} {s : CPU} (pc : s.pc = base + 0x7e#64)
    (image : Loaded (familyAt base) s.mem) (exec : CodeGrants instructions base s)
    (reads : ∀ i : Fin 13,
      (Access.read (s.reg 2 + BitVec.ofNat 64 (64 + 8 * i.val)) .double).permitted s.mem = true) :
    Replay (familyAt base) s (observations leave s) (finished s) :=
  fragment_replay leave_checked pc image exec (unspill_data s reads)

structure Restored (original s : CPU) : Prop where
  sp : s.reg 2 = original.reg 2 - 176#64
  readSlot : ∀ i : Fin 13,
    s.mem.read64 (s.reg 2 + BitVec.ofNat 64 (64 + 8 * i.val)) = original.reg (frameSlot i.val).register

structure Returned (original s out : CPU) : Prop where
  pc : out.pc = original.reg 1
  sp : out.reg 2 = original.reg 2
  registers : ∀ i : Fin 13, out.reg (frameSlot i.val).register = original.reg (frameSlot i.val).register
  memory : out.mem = s.mem

private theorem saved_registers_avoid_sp : ∀ i : Fin 13, (frameSlot i.val).register ≠ 2#5 :=
  by decide +kernel

theorem leave_effect {original s : CPU} (slots : Restored original s)
    (aligned : (original.reg 1).toNat % 2 = 0) : Returned original s (finished s) := by
  rw [leave_run]
  refine ⟨?_, ?_, ?_, restoredFrame_memory .entry s⟩
  · rw [restoredFrame_pc]
    change (s.mem.read64 (s.reg 2 + 64#64) &&& ~~~(1 : Addr)) = original.reg 1
    have link : s.mem.read64 (s.reg 2 + 64#64) = original.reg 1 := slots.readSlot 0
    rw [link, aligned_link _ aligned]
  · change (restoredFrame .entry s).reg 2#5 = original.reg 2#5
    rw [restoredFrame_sp]
    change s.reg 2 + 176#64 = original.reg 2
    rw [slots.sp]
    exact BitVec.sub_add_cancel _ _
  · intro i
    rw [restoredFrame_slot .entry s _ (frameSlot_mem i) (saved_registers_avoid_sp i),
      FrameSlot.address, frameSlot_index]
    exact slots.readSlot i

end Discv5.Imported.Secp256k1PointAffine.RISCV64
