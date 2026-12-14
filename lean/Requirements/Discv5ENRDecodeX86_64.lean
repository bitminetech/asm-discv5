import ImportedProofs.Discv5ENRDecode.X86PairedRun

namespace Discv5.ENRDecode.X86_64

open X86 Crypto.X86_64
open Crypto.Baseline (CallAccess DataRace)

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- The ELF assembler resolves intra-object calls. COFF and Mach-O
    retain branch relocations for all thirteen instructions. The key
    table is checked separately at offset 1184 in every artifact. -/
def archiveFor (elf : Bool) (layout : LinkLayout) : List UInt8 :=
  let sites := if elf then [104, 954, 1134] else (callEdges layout).map Prod.fst
  sites.foldl (fun code site =>
    code.set (site + 1) 0 |>.set (site + 2) 0 |>.set (site + 3) 0 |>.set (site + 4) 0)
    (bytes layout)

theorem archive_from_layout (elf : Bool) (layout : LinkLayout) :
    archiveFor elf layout = archiveFor elf .linuxNode := by
  cases elf <;> cases layout <;> decide +kernel

def requirements : Discv5.Baseline.Requirements where
  image := archiveFor true .linuxNode
  reference := ∀ layout (d : Deployment layout) (c : Invocation d) env tick,
    ∃ obs out, c.Scheduled env tick obs out ∧ c.Published out
  abi := ∀ layout (d : Deployment layout) (c : Invocation d) env tick,
    ∃ obs out, c.Scheduled env tick obs out ∧ out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
      (∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧
      platformState out = platformState c.cpu ∧ out.ms = none
  memorySafety := ∀ layout (d : Deployment layout) (c : Invocation d) env tick,
    ∃ obs out, c.Scheduled env tick obs out ∧ (∀ e ∈ obs, CallAccess d.scope e.access) ∧
      (∀ p, d.scope.protected p → ¬d.scope.exclusive p → out.mem.read p = c.cpu.mem.read p) ∧
      d.stack.bytes + d.link.bytes = 1928
  termination := ∀ layout (d : Deployment layout) (c : Invocation d) env tick,
    ∃ obs out, c.Scheduled env tick obs out ∧ obs.length ≤ instructionBudget ∧ out.ms = none
  concurrency := ∀ layout (d : Deployment layout) (c : Invocation d) env tick,
    ∃ obs out, c.Scheduled env tick obs out ∧
      ∀ e ∈ obs, ∀ time cpu, ¬DataRace e.access (env.event time cpu)
  publicTrace := ∀ layout (d : Deployment layout) (a b : Invocation d) envA envB tickA tickB,
    PublicInput a b → ∃ obs u v, a.Scheduled envA tickA obs u ∧ b.Scheduled envB tickB obs v
  disclosure := ∀ layout (d : Deployment layout) (c : Invocation d) env tick,
    ∃ obs out, c.Scheduled env tick obs out ∧ c.Published out
  timing := ∀ layout (d : Deployment layout) (a b : Invocation d) envA envB tickA tickB
    (cost : Observation → Nat), PublicInput a b → ∃ left right u v,
      a.Scheduled envA tickA left u ∧ b.Scheduled envB tickB right v ∧
      (left.map cost).sum = (right.map cost).sum
  effects := ∀ layout (d : Deployment layout) (c : Invocation d) env tick,
    ∃ obs out, c.Scheduled env tick obs out ∧ ∀ e ∈ obs,
      (∀ p, ¬e.access.releases p) ∧ (∀ p, ¬e.access.changesProtection p)

end Discv5.ENRDecode.X86_64
