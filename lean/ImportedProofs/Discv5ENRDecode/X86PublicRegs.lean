import ImportedProofs.Discv5ENRDecode.X86Block

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.P256.PointLoad.X86_64 (parentTrace)
/-- Reduce the concrete instruction list after identifying only its public
    address operands. Flags, oracle, unrelated registers and memory remain
    independent on both sides. -/
macro "public_regs" s:ident t:ident : tactic =>
  `(tactic| (
    rcases $s:ident with ⟨r, ip, f, mem, fs, gs, xmm, mxcsr, mmx, oracle, ms⟩
    rcases $t:ident with ⟨r', ip', f', mem', fs', gs', xmm', mxcsr', mmx', oracle', ms'⟩
    cases r
    cases r'
    dsimp only at *
    subst_vars
    rfl))

end Discv5.ENRDecode.X86_64
