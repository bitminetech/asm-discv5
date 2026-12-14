import ImportedProofs.Discv5ChallengeNew.RISCV64.DrawResult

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

open Discv5.Copy.RISCV64 (codeRegion CodeLoaded LinuxBoundary virtualMemory)
local notation "CopyMap" => Discv5.Copy.RISCV64.Placement
variable {copy : CopyMap}

open Discv5.Random.RISCV64 (entered entry_registers outputRegion wrapperRegion shaAddress)
open Discv5.MessageDecrypt.RISCV64 (childView restoreRights)

open Discv5.Random.RISCV64 (WrapperEffect wholeFrame)
variable {draw : Draw} {completed : CPU}

theorem random_below (entry : Entry layout ordinary p linked s initial)
    (args : DrawArgs linked s current draw) :
    ∀ a, (wholeFrame (entered linked (drawChild linked s current))).Contains a → ¬(saveStack s).Contains a := by
  have depth := entry.stackDepth
  have top : (frame s).toNat = (s.reg 2).toNat - 112 := by
    unfold frame
    rw [← BitVec.sub_eq_add_neg, BitVec.toNat_sub_of_le]
    · rfl
    · change 112 ≤ (s.reg 2).toNat
      omega
  have saved := (digest_stack entry).1
  have room : (480#64).toNat ≤ (digestStack s).toNat := by change 480 ≤ _; omega
  intro a written read
  change _ ∧ a.toNat <
    ((entered linked (drawChild linked s current)).reg 2 - 480#64).toNat + 688 at written
  rw [draw_stack linked s current args.sp, BitVec.toNat_sub_of_le room, show (480#64).toNat = 480 from rfl] at written
  have ge : (frame s).toNat ≤ a.toNat := read.1
  omega

theorem draw_spills (entry : Entry layout ordinary p linked s initial)
    (args : DrawArgs linked s current draw) (saved : SavedFrame s current)
    (effect : WrapperEffect linked (drawChild linked s current) completed) :
    SavedFrame s (restoreRights current completed) := by
  intro a hit
  have held := (stack_geometry entry.stackDepth entry.stackAligned).2.2.2 a hit
  have output := random_chunk_is_slot (current := drawChild linked s current) (linked := linked)
    entry.slotFits (Nat.le_trans draw.fit (by decide)) args.dst args.width
  apply Eq.trans _ (saved a hit)
  exact effect.frame a (fun h => random_below entry args a h hit)
    (fun h => (tail_frames entry).2.1 _ held (random_counter_loan (current := drawChild linked s current)
      (linked := linked) args.state _ h))
    (fun h => (tail_frames entry).1 _ held (output _ h))

theorem draw_retain (entry : Entry layout ordinary p linked s initial)
    (args : DrawArgs linked s current draw)
    (effect : WrapperEffect linked (drawChild linked s current) completed)
    (i : Nat) (bound : i < 136) (outside : i < draw.offset ∨ draw.offset + 16 ≤ i) :
    (restoreRights current completed).mem.read8 (cell s i) = current.mem.read8 (cell s i) := by
  have held := cell_in entry.slotFits bound
  have space := draw.fit
  apply effect.frame
  · intro h
    exact (tail_frames entry).1 _ (random_stack_loan entry.stackDepth
      (show (drawChild linked s current).reg 2 = frame s from args.sp) _ h) held
  · intro h
    exact (tail_frames entry).2.2.1 _ held (random_counter_loan (current := drawChild linked s current)
      (linked := linked) args.state _ h)
  · rw [random_output_loan (current := drawChild linked s current) args.dst args.width]
    change ¬(part s draw.offset 16).Contains (cell s i)
    rw [part_contains entry.slotFits (by omega) bound]
    omega

end Discv5.ChallengeNew.RISCV64
