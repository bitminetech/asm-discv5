import Proofs.Discv5SessionPutX86_64CallerRegions
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
open Discv5.SessionPut.ExpectedX86_64
set_option maxRecDepth 8000

theorem public_return_from_entry
    {aa ab : Discv5.SessionFind.X86_64.Authority}
    {a1 a2 b1 b2 : Discv5.Copy.X86_64.Grants} {sa sb : Address} {a b : Cpu}
    (pa : TerminationPolicy aa a1 a2 sa a) (pb : TerminationPolicy ab b1 b2 sb b)
    (ca : CallerRegions a) (cb : CallerRegions b) (pubEq : PublicInputs a b)
    (lowA : 128 ≤ a.regs.rsp.toNat) (upA : a.regs.rsp.toNat + 8 ≤ 2^64)
    (lowB : 128 ≤ b.regs.rsp.toNat) (upB : b.regs.rsp.toNat + 8 ≤ 2^64) :
    ∃ ta tb ea eb, Replay a.rip sa a ea ta ∧ Replay b.rip sb b eb tb ∧
      ta.rip = sa ∧ tb.rip = sb ∧ SlotEffect a ta ∧ SlotEffect b tb ∧
      Frame a ta ∧ Frame b tb ∧ ta.regs.rax = tb.regs.rax := by
  obtain ⟨ta, ea, ra, pca, effectA, frameA, progressA⟩ := entry_regions_progress pa ca lowA upA
  obtain ⟨tb, eb, rb, pcb, effectB, frameB, progressB⟩ := entry_regions_progress pb cb lowB upB
  refine ⟨ta, tb, ea, eb, ra, rb, pca, pcb, effectA, effectB, frameA, frameB, ?_⟩
  exact effectA.1.trans ((public_selected_address a b pubEq).trans effectB.1.symm)

end Discv5.SessionPut.X86_64
