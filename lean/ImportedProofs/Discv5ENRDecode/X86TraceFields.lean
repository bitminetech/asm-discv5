import ImportedProofs.Discv5ENRDecode.X86PublicRegs

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.P256.PointLoad.X86_64 (parentTrace)

set_option maxHeartbeats 4500000
set_option maxRecDepth 32000

theorem trace542 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (r10 : s.regs.r10 = t.regs.r10)
    : parentTrace Block.at542.ops s = parentTrace Block.at542.ops t := by
  public_regs s t

theorem trace569 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (r11 : s.regs.r11 = t.regs.r11)
    : parentTrace Block.at569.ops s = parentTrace Block.at569.ops t := by
  public_regs s t

theorem trace575 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    : parentTrace Block.at575.ops s = parentTrace Block.at575.ops t := by
  public_regs s t

theorem trace589 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (r11 : s.regs.r11 = t.regs.r11)
    : parentTrace Block.at589.ops s = parentTrace Block.at589.ops t := by
  public_regs s t

theorem trace600 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (rsp : s.regs.rsp = t.regs.rsp)
    : parentTrace Block.at600.ops s = parentTrace Block.at600.ops t := by
  public_regs s t

theorem trace611 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (r11 : s.regs.r11 = t.regs.r11)
    : parentTrace Block.at611.ops s = parentTrace Block.at611.ops t := by
  public_regs s t

theorem trace622 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    : parentTrace Block.at622.ops s = parentTrace Block.at622.ops t := by
  public_regs s t

theorem trace632 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (r8 : s.regs.r8 = t.regs.r8)
    (r12 : s.regs.r12 = t.regs.r12)
    : parentTrace Block.at632.ops s = parentTrace Block.at632.ops t := by
  public_regs s t

theorem trace651 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    : parentTrace Block.at651.ops s = parentTrace Block.at651.ops t := by
  public_regs s t

end Discv5.ENRDecode.X86_64
