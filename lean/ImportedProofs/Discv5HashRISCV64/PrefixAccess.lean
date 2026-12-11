import ImportedProofs.Discv5HashRISCV64.Prefix

namespace Discv5.Hash.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (allPerm_true_iff)
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerPlatform PeerWrite VirtualState)

structure PrefixGeometry (s : CPU) : Prop where
  stackAvailable : 448 ≤ (s.reg 2).toNat
  stackAligned : (s.reg 2).toNat % 16 = 0
  stackWrite : s.mem.canWrite (wrapperFrame s) 448 = true

theorem frame_aligned {s : CPU} (g : PrefixGeometry s) : (wrapperFrame s).toNat % 16 = 0 := by
  have available := g.stackAvailable
  have aligned := g.stackAligned
  unfold wrapperFrame
  rw [BitVec.toNat_sub]
  rw [show (448#64).toNat = 448 from rfl]
  omega

theorem write_slot {s : CPU} (g : PrefixGeometry s) (off : Nat) (aligned : off % 8 = 0)
    (extent : off + 8 ≤ 448) :
    (Access.write (wrapperFrame s + BitVec.ofNat 64 off) .double).permitted s.mem = true := by
  have stackAligned := frame_aligned g
  have small : off < 2^64 := by omega
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, Discv5.Reseed.RISCV64.byte_write_span _ _ g.stackWrite extent⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  omega

theorem prefix_permissions {s : CPU} (linked : LinkedImage) (g : PrefixGeometry s) :
    ∀ a ∈ Discv5.Reseed.RISCV64.dataTrace (prefixOps linked) s, a.permitted s.mem = true := by
  rw [prefix_trace]
  intro a member
  rcases List.mem_append.mp member with saved | header
  · obtain ⟨slot, seen, rfl⟩ := List.mem_map.mp saved
    have geometry : ∀ slot ∈ saveLocations, slot.2 % 8 = 0 ∧ slot.2 + 8 ≤ 448 := by decide +kernel
    exact write_slot g _ (geometry slot seen).1 (geometry slot seen).2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at header
    rcases header with rfl | rfl | rfl
    · exact write_slot g 112 (by decide) (by decide)
    · exact write_slot g 120 (by decide) (by decide)
    · exact write_slot g 128 (by decide) (by decide)

theorem prefix_memory {linked : LinkedImage} {s : CPU}
    (g : PrefixGeometry s) (loaded : WrapperLoaded linked (wrappedAddress linked) s.mem)
    (executable : s.mem.canExec (wrappedAddress linked) 104 = true) :
    LinearMemory linked (wrappedAddress linked) s (prefixBlock linked) :=
  LinearMemory.of_trace (linear_spans linked).1 loaded executable (prefix_permissions linked g)

theorem prefix_logical {linked : LinkedImage} {s : CPU}
    (g : PrefixGeometry s) (loaded : WrapperLoaded linked (wrappedAddress linked) s.mem)
    (executable : s.mem.canExec (wrappedAddress linked) 104 = true)
    (atEntry : s.pc = wrappedAddress linked) :
    LogicalLocalPath linked (wrappedAddress linked) s (prefixBlock linked) (prefixState linked s) ∧
      (prefixState linked s).pc = callPC linked .copy := by
  have members : ∀ site ∈ prefixBlock linked, site ∈ sites linked :=
    fun _ within => List.mem_of_mem_take within
  have fits : (wrappedAddress linked).toNat + 104 ≤ 2^64 := by cases linked <;> decide +kernel
  have align : (wrappedAddress linked).toNat % 4 = 0 := by cases linked <;> decide +kernel
  have first : s.pc = wrappedAddress linked + BitVec.ofNat 64 0 := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using atEntry
  obtain ⟨replay,pc⟩ := (prefix_memory g loaded executable).replay (linear_spans linked).1 members fits align first
  exact ⟨replay,pc⟩

end Discv5.Hash.RISCV64
