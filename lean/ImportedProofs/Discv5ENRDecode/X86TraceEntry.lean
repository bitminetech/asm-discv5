import ImportedProofs.Discv5ENRDecode.X86PublicRegs

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.P256.PointLoad.X86_64 (parentTrace)

set_option maxHeartbeats 4500000
set_option maxRecDepth 32000

theorem trace0 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (rsp : s.regs.rsp = t.regs.rsp)
    : parentTrace Block.at0.ops s = parentTrace Block.at0.ops t := by
  public_regs s t

theorem trace28 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (rbp : s.regs.rbp = t.regs.rbp)
    : parentTrace Block.at28.ops s = parentTrace Block.at28.ops t := by
  public_regs s t

theorem trace42 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    : parentTrace Block.at42.ops s = parentTrace Block.at42.ops t := by
  public_regs s t

theorem trace55 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (rbx : s.regs.rbx = t.regs.rbx)
    : parentTrace Block.at55.ops s = parentTrace Block.at55.ops t := by
  public_regs s t

theorem trace68 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    : parentTrace Block.at68.ops s = parentTrace Block.at68.ops t := by
  public_regs s t

theorem trace80 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (rbx : s.regs.rbx = t.regs.rbx)
    (rbp : s.regs.rbp = t.regs.rbp)
    : parentTrace Block.at80.ops s = parentTrace Block.at80.ops t := by
  public_regs s t

theorem trace109 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    : parentTrace Block.at109.ops s = parentTrace Block.at109.ops t := by
  public_regs s t

theorem trace150 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (rsp : s.regs.rsp = t.regs.rsp)
    : parentTrace Block.at150.ops s = parentTrace Block.at150.ops t := by
  public_regs s t

end Discv5.ENRDecode.X86_64
