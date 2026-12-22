import ImportedProofs.Secp256k1Sign.WhoEmptyReadX86_64

namespace Discv5.OnWhoareyou.X86_64.Example

open X86
open Crypto.X86_64 (byteView)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase frame_saved_outside frame_saved_memory)
open Discv5.Baseline (Address Region)

set_option maxRecDepth 54000
set_option maxHeartbeats 5800000

open Discv5.RequestFind.X86_64 (memoryImage)

theorem lookup_loaded : RequestFind.X86_64.ImageLoaded 2089552 entered.mem := by
  unfold RequestFind.X86_64.ImageLoaded memoryImage
  let f := fun j : Nat => UInt8.ofBitVec (contents (2089552#64 + BitVec.ofNat 64 j))
  refine Eq.trans (b := (List.range RequestFind.Image.x86_64.length).map f) ?_ (by unfold f; decide +kernel)
  apply List.map_congr_left
  intro j hj
  have bound : j < 256 := lt_of_lt_of_le (List.mem_range.mp hj) (by decide +kernel)
  apply congrArg UInt8.ofBitVec
  apply read_text
  · change 1048576 ≤ (2089552#64 + BitVec.ofNat 64 j).toNat
    rw [index (by omega)]
    omega
  · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (inside bound))))

open Discv5.Model.ByteEqual.X86_64 (codeBytes offsets instructions siteBytes)

def start (site : Fin 14) := Model.ByteEqual.X86_64.offsets[site.val]!
def width (site : Fin 14) := instructions[site.val]!.len

theorem compare_loaded : Model.ByteEqual.X86_64.ImageLoaded 2082176 entered.mem := by
  let f := fun site : Fin 14 => fun j : Nat =>
    UInt8.ofBitVec (contents (2082176#64 + BitVec.ofNat 64 (start site) + BitVec.ofNat 64 j))
  have eq : ∀ site : Fin 14, start site + width site ≤ 128 ∧
      (List.range (width site)).map (f site) = siteBytes site := by
    unfold f
    decide +kernel
  intro site
  obtain ⟨fit,lookup⟩ := eq site
  refine Eq.trans ?_ lookup
  apply List.map_congr_left
  intro j hj
  have small : j < width site := List.mem_range.mp hj
  have bound : start site + j < 128 := by omega
  apply congrArg UInt8.ofBitVec
  apply read_text
  · change 1048576 ≤ (2082176#64 + BitVec.ofNat 64 (start site) + BitVec.ofNat 64 j).toNat
    rw [BitVec.add_assoc,← BitVec.ofNat_add,index (by omega)]
    omega
  · change 2082176#64 + BitVec.ofNat 64 (start site) + BitVec.ofNat 64 j ∈ locations
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (inside bound))))))

end Discv5.OnWhoareyou.X86_64.Example
