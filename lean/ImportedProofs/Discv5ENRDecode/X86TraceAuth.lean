import ImportedProofs.Discv5ENRDecode.X86PublicRegs

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.P256.PointLoad.X86_64 (parentTrace)

set_option maxHeartbeats 4500000
set_option maxRecDepth 32000

theorem trace959 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    : parentTrace Block.at959.ops s = parentTrace Block.at959.ops t := by
  public_regs s t

theorem trace968 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    : parentTrace Block.at968.ops s = parentTrace Block.at968.ops t := by
  public_regs s t

theorem trace1066 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (rsp : s.regs.rsp = t.regs.rsp)
    : parentTrace Block.at1066.ops s = parentTrace Block.at1066.ops t := by
  public_regs s t

theorem trace1084 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    : parentTrace Block.at1084.ops s = parentTrace Block.at1084.ops t := by
  public_regs s t

theorem trace1111 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    : parentTrace Block.at1111.ops s = parentTrace Block.at1111.ops t := by
  public_regs s t

theorem trace1139 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    : parentTrace Block.at1139.ops s = parentTrace Block.at1139.ops t := by
  public_regs s t

theorem trace1144 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (rbp : s.regs.rbp = t.regs.rbp)
    : parentTrace Block.at1144.ops s = parentTrace Block.at1144.ops t := by
  public_regs s t

end Discv5.ENRDecode.X86_64
