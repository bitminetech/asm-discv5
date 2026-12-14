import ImportedProofs.Discv5RLPDecode.Expected
import RlpProofs.X86_64.Target

namespace Discv5.RLPDecode.X86

open _root_.X86

def ambient (s : Cpu) :=
  (s.fsBase, s.gsBase, s.xmm, s.mmx, s.mxcsr)

noncomputable def target : Rlp.Baseline.Target Cpu :=
  { Rlp.X86_64.target with
    returned := fun p before after =>
      Rlp.X86_64.returned p before after ∧ ambient after = ambient before }

end Discv5.RLPDecode.X86
