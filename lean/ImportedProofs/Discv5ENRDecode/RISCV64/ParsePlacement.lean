import ImportedProofs.Discv5ENRDecode.RISCV64.ParseLayout

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Crypto.Reference (ByteList)
open Crypto.Baseline (Region Authority)
open Crypto.HMACSHA256 (regionSlice_inside)
open Rlp.Layout (Call Separated)
open Rlp.Baseline (Placement)

variable {linked : LinkedImage} {s t : CPU} {size : Nat} {input : ByteList}

def parseCode (linked : LinkedImage) : Region := ⟨parserAddress linked, 464⟩
def parsePlace (linked : LinkedImage) (s : CPU) : Placement where
  code := parseCode linked
  stack := ⟨frameBase s, 0⟩
  returnAddress := linkedAddress linked + 102#64
  callerLink := ⟨frameBase s, 0⟩

def parseAuth (linked : LinkedImage) (s : CPU) (input : ByteList) : Authority where
  readable a := (inputBuffer s input).Contains a ∨ (tableRegion s).Contains a
  writable a := (tableRegion s).Contains a
  executable a := (parseCode linked).Contains a

theorem parse_geometry (linked : LinkedImage) :
    (parseCode linked).Valid ∧ ¬(parseCode linked).Contains (linkedAddress linked + 102#64) ∧
    (linkedAddress linked + 102#64).toNat % 2 = 0 ∧ (parserAddress linked).toNat % 4 = 0 := by
  unfold Region.Valid Region.Contains
  cases linked <;> decide +kernel

theorem no_stack (a b : Addr) : ¬(Region.mk b 0).Contains a := by
  unfold Region.Contains
  simp

theorem empty_valid (a : Addr) : (Region.mk a 0).Valid := by
  change a.toNat + 0 ≤ 2^64
  exact Nat.le_of_lt a.isLt

theorem parse_placement (b : Buffers s input size) (enough : 10240 ≤ size)
    (apart : (parseCode linked).Disjoint (scratchBuffer s size))
    (ok : 0 < input.bytes.size ∧ input.bytes.size ≤ 300) :
    (parsePlace linked s).valid (parseRequest s input ok).call (parseAuth linked s input) := by
  obtain ⟨code, ret, _⟩ := parse_geometry linked
  refine ⟨code, empty_valid _, empty_valid _, ret, fun _ h => h, ?_, fun _ hit => hit, ?_, ?_⟩
  · change Separated [parseCode linked, inputBuffer s input] [⟨frameBase s, 0⟩, tableRegion s]
    have empty (r : Region) : (Region.mk (frameBase s) 0).Disjoint r :=
      fun a h => no_stack a _ h.1
    constructor
    · simp [empty]
    · intro w hw r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw hr
      rcases hw with rfl | rfl
      · exact empty r
      rcases hr with rfl | rfl
      · exact fun a h => apart a ⟨h.2, b.table_inside enough a h.1⟩
      · exact fun a h => b.inputScratch a ⟨h.2, b.table_inside enough a h.1⟩
  · intro a h
    rcases h with (head | body) | header | below
    · left
      apply regionSlice_inside _ 0 24 b.record.valid b.header_fits a
      simpa only [Crypto.HMACSHA256.regionSlice, BitVec.add_zero] using head
    · left
      apply regionSlice_inside _ input.offset (1 * input.bytes.size) b.record.valid _ a body
      obtain ⟨_, _, _, payload⟩ := b.inputLayout
      change input.offset + 1 * input.bytes.size ≤ input.size
      omega
    · right
      apply regionSlice_inside _ 0 8 (b.table_valid enough) (by change 0 + 8 ≤ 9624; decide) a
      simpa only [Crypto.HMACSHA256.regionSlice, BitVec.add_zero] using header
    · exact (no_stack a _ below).elim
  · intro a h
    rcases h with below | ⟨r, member, hit⟩
    · exact (no_stack a _ below).elim
    have eq : r = tableRegion s := List.mem_singleton.mp member
    subst r
    exact ⟨.inr hit, hit⟩

end Discv5.ENRDecode.RISCV64
