import ImportedProofs.Discv5ChallengeNew.RISCV64.RandomPrefix
import ImportedProofs.Discv5ChallengeNew.RISCV64.SlotBounds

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

open Discv5.Random.RISCV64 (copyAddress copyEntered outputRegion portion remaining)
open Discv5.Copy.RISCV64 (pointer sourcePointer count output)
open Discv5.Model.ByteEqual.RISCV64 (region_contains_offset)

def digestStack (s : CPU) : Addr := frame s - 208#64
def digestLink (linked : LinkedImage) := Discv5.Random.RISCV64.resumePC linked .copy
def digestSource (s : CPU) (width : Nat) : Region := ⟨digestStack s + 176#64, width⟩

/-- The copy image remains read-only throughout the parent and nested calls.
The Linux mapping covers the digest on the nested stack and any remaining
portion of the caller's slot. -/
structure DigestPlatform (layout : TranslatedMemory) (ordinary : Addr → Prop) (linked : LinkedImage)
    (s : CPU) (initial : RegisterMachine) (copy : CopyMap) : Prop where
  readOnly : ∀ a, (codeRegion (fieldBase linked)).Contains a → ¬ordinary (layout.backing a)
  executable : copy.executable (digestLink linked)
  ram : ∀ q, SystemRegistersAgree initial q → RAMFrame ordinary initial q →
    ∀ dst : Region, dst.Valid → dst.size ≤ 32 → (∀ a, dst.Contains a → (slot s).Contains a) →
    LinuxBoundary copy q (codeRegion (fieldBase linked)) (digestSource s dst.size) dst

theorem digest_loaded {q : RegisterMachine} (entry : Entry layout ordinary p linked s initial)
    (platform : CopyPlatform layout ordinary linked s initial copy)
    (digest : DigestPlatform layout ordinary linked s initial copy) (image : CopyImage linked s)
    (ram : RAMFrame ordinary initial q) : CodeLoaded copy (fieldBase linked) q := by
  intro i
  have full := copy_loaded entry platform image entry.start i
  have visible := region_contains_offset _ (copy_layout linked .sender).1 i.val i.isLt
  unfold virtualMemory at full ⊢
  rw [platform.mapping] at full ⊢
  exact (congrArg (fun x : Option (BitVec 8) => x.getD 0) (ram _ (digest.readOnly _ visible))).trans full

theorem digest_stack (entry : Entry layout ordinary p linked s initial) :
    (digestStack s).toNat = (s.reg 2).toNat - 320 ∧ (digestStack s).toNat % 16 = 0 := by
  have eq : digestStack s = s.reg 2 - 320#64 := by
    unfold digestStack frame
    have shift (v : BitVec 64) : v + (-112#64) - 208#64 = v - 320#64 := by bv_decide
    exact shift _
  have depth := entry.stackDepth
  have align := entry.stackAligned
  rw [eq, BitVec.toNat_sub_of_le (show (320#64).toNat ≤ (s.reg 2).toNat by
    change 320 ≤ (s.reg 2).toNat; omega), show (320#64).toNat = 320 from rfl]
  omega

theorem digest_span (entry : Entry layout ordinary p linked s initial) {n : Nat} (bound : n ≤ 32) :
    (digestSource s n).Valid ∧ ∀ a, (digestSource s n).Contains a → (wholeStack s).Contains a := by
  have depth := entry.stackDepth
  have top := (s.reg 2).isLt
  have base := (digest_stack entry).1
  have lo : (digestStack s + 176#64).toNat = (s.reg 2).toNat - 144 := by
    rw [BitVec.toNat_add, base, show (176#64).toNat = 176 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega
  simp only [Region.Valid, Region.Contains, digestSource, wholeStack, lo]
  constructor
  · omega
  · intro a within
    rw [BitVec.toNat_sub_of_le depth, show (800#64).toNat = 800 from rfl]
    omega

theorem digest_target {t : CPU} (valid : (outputRegion t).Valid)
    (inside : ∀ a, (outputRegion t).Contains a → (slot s).Contains a) :
    (⟨t.reg 18, portion t⟩ : Region).Valid ∧
      ∀ a, (⟨t.reg 18, portion t⟩ : Region).Contains a → (slot s).Contains a := by
  have bound : portion t ≤ remaining t := Nat.min_le_left _ _
  exact ⟨le_trans (Nat.add_le_add_left bound _) valid, fun a h => inside a
    ⟨h.1, lt_of_lt_of_le h.2 (Nat.add_le_add_left bound _)⟩⟩

end Discv5.ChallengeNew.RISCV64
