import ImportedProofs.Secp256k1ECDH.RISCV64.PublicValidation

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.X25519.Invert.RISCV64 (Op observations observations_append public_fragment scalar)
open Secp256k1LiftX.RISCV64 (fragment_trace)
open Crypto.HMACSHA256.RISCV64 (frameSlots)

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem leave_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    observations leaveFrame s = observations leaveFrame t := by
  have same : PublicFlow [2] s t := ⟨pc, by simpa using sp⟩
  have body : leaveFrame = (frameSlots.map restore ++ [scalar (.addi 2 2 400#64) 2]) ++
      [scalar .ret 2] := by rw [List.append_assoc]; rfl
  obtain ⟨events, final⟩ := public_fragment (ops := frameSlots.map restore ++ [scalar (.addi 2 2 400#64) 2])
    (final := [2]) same (by decide +kernel)
  have last (u : CPU) : observations [scalar .ret 2] u = [[Access.fetch u.pc 2]] := rfl
  rw [body, observations_append, observations_append _ _ t, events, last, last, final.pc]

theorem finish_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2)
    (dst : s.reg 18 = t.reg 18) :
    publishEvents s = publishEvents t ∧
      observations leaveFrame (published s) = observations leaveFrame (published t) := by
  have same : PublicFlow [2] s t := ⟨pc, by simpa using sp⟩
  have first : observations beforeTag s = observations beforeTag t :=
    fragment_trace same (by decide +kernel)
  have tag (u : CPU) : orTag.accesses (tagSite u) = [Access.fetch (u.pc + 6#64) 4] := by
    rw [← (tag_sites u).1]; rfl
  have pair : PublicFlow [2, 18] (afterSite s) (afterSite t) := by
    have a := (tag_sites s).2.2
    have b := (tag_sites t).2.2
    refine ⟨by rw [a.1, b.1, pc], ?_⟩
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact a.2.2.1.trans (sp.trans b.2.2.1.symm)
    · exact a.2.2.2.trans (dst.trans b.2.2.2.symm)
  have rest : observations afterTag (afterSite s) = observations afterTag (afterSite t) :=
    fragment_trace pair (by decide +kernel)
  have l := publish_effect s
  have r := publish_effect t
  exact ⟨by rw [publishEvents, publishEvents, first, rest, tag, tag, pc],
    leave_public (by rw [l.pc, r.pc, pc]) (by rw [l.stack, r.stack, sp])⟩

end Discv5.Imported.Secp256k1ECDH.RISCV64
