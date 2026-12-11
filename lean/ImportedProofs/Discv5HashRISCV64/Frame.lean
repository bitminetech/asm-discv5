import ImportedProofs.Discv5HashRISCV64.AfterCopy
import ImportedProofs.Discv5ReseedRISCV64.Eager

namespace Discv5.Hash.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Discv5.Reseed.RISCV64 (KeepsEager run_eager projection_eager writesAddress)

def wrapperStack (initial : CPU) : Region := ⟨wrapperFrame initial,448⟩

theorem wrapper_stack_valid {s : CPU} (geometry : PrefixGeometry s) : (wrapperStack s).Valid := by
  have size := geometry.stackAvailable
  unfold wrapperStack Region.Valid wrapperFrame
  rw [BitVec.toNat_sub, show (448#64).toNat = 448 from rfl]
  have representable := (s.reg 2).isLt
  simp only [show 2 ^ 64 = 18446744073709551616 from rfl] at representable ⊢
  omega

theorem prefix_write_in_frame {s : CPU} (geometry : PrefixGeometry s)
    {a : Addr} {e : Access} (event : e ∈ prefixWrites s) (writes : writesAddress a e) :
    (wrapperStack s).Contains a := by
  have allowed (off : Nat) (bound : off + 8 ≤ 448)
      (h : writesAddress a (.write (wrapperFrame s + BitVec.ofNat 64 off) .double)) :
      (wrapperStack s).Contains a := by
    obtain ⟨i,hi,rfl⟩ := h
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact caller_region_contains_offset (wrapperStack s) (wrapper_stack_valid geometry) (off + i) (by
      change i < 8 at hi
      change off + i < 448
      omega)
  rcases List.mem_append.mp event with saved | header
  · obtain ⟨u,existsSlot,rfl⟩ := List.mem_map.mp saved
    have within : ∀ slot ∈ saveLocations, slot.2 + 8 ≤ 448 := by decide +kernel
    exact allowed u.2 (within u existsSlot) writes
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at header
    rcases header with rfl | rfl | rfl
    · exact allowed 112 (by decide) writes
    · exact allowed 120 (by decide) writes
    · exact allowed 128 (by decide) writes

theorem setup_headers_outside {linked : LinkedImage} {s : CPU} (geometry : PrefixGeometry s)
    {a : Addr} (apart : ¬(wrapperStack s).Contains a) : (headerMemory s).read8 a = s.mem.read8 a := by
  rw [← copyEntered_memory linked s]
  exact copy_memory_live linked s a (fun _ inList writes => apart (prefix_write_in_frame geometry inList writes))

end Discv5.Hash.RISCV64
