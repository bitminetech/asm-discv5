import Requirements.Discv5ShellNowX86_64Windows
import Proofs.Discv5ENREndpointX86_64Memory

namespace Discv5.ShellNow.X86_64.Windows
open X86 Discv5.Baseline

theorem homeWrites_frame (c : Completion) (sp a : Val) (m : Mem)
    (outside : ∀ j : Fin 32, a ≠ sp + 8 + BitVec.ofNat 64 j.val) :
    (c.writeHome sp m).read a = m.read a := by
  unfold Completion.writeHome
  induction c.homeWrites generalizing m with
  | nil => rfl
  | cons cell cells ih =>
    obtain ⟨i, byte⟩ := cell
    rw [List.foldl_cons, ih, Mem.read_write_ne _ _ _ _ (outside i)]

end Discv5.ShellNow.X86_64.Windows
