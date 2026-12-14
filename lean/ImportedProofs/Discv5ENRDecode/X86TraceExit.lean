import ImportedProofs.Discv5ENRDecode.X86PublicRegs

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.P256.PointLoad.X86_64 (parentTrace)

set_option maxHeartbeats 4500000
set_option maxRecDepth 32000

theorem trace1154 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    : parentTrace Block.at1154.ops s = parentTrace Block.at1154.ops t := by
  public_regs s t

theorem trace1158 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    : parentTrace Block.at1158.ops s = parentTrace Block.at1158.ops t := by
  public_regs s t

theorem trace1163 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (rsp : s.regs.rsp = t.regs.rsp)
    : parentTrace Block.at1163.ops s = parentTrace Block.at1163.ops t := by
  public_regs s t

end Discv5.ENRDecode.X86_64
