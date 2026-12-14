import ImportedProofs.Discv5ENRDecode.X86PublicRegs

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.P256.PointLoad.X86_64 (parentTrace)

set_option maxHeartbeats 4500000
set_option maxRecDepth 32000

theorem trace747 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (r8 : s.regs.r8 = t.regs.r8)
    (r12 : s.regs.r12 = t.regs.r12)
    : parentTrace Block.at747.ops s = parentTrace Block.at747.ops t := by
  public_regs s t

theorem trace772 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    : parentTrace Block.at772.ops s = parentTrace Block.at772.ops t := by
  public_regs s t

theorem trace778 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (rsi : s.regs.rsi = t.regs.rsi)
    (r11 : s.regs.r11 = t.regs.r11)
    : parentTrace Block.at778.ops s = parentTrace Block.at778.ops t := by
  public_regs s t

theorem trace786 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    : parentTrace Block.at786.ops s = parentTrace Block.at786.ops t := by
  public_regs s t

theorem trace792 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    : parentTrace Block.at792.ops s = parentTrace Block.at792.ops t := by
  public_regs s t

theorem trace797 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (r8 : s.regs.r8 = t.regs.r8)
    : parentTrace Block.at797.ops s = parentTrace Block.at797.ops t := by
  public_regs s t

theorem trace803 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    : parentTrace Block.at803.ops s = parentTrace Block.at803.ops t := by
  public_regs s t

theorem trace814 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (r12 : s.regs.r12 = t.regs.r12)
    : parentTrace Block.at814.ops s = parentTrace Block.at814.ops t := by
  public_regs s t

theorem trace827 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    : parentTrace Block.at827.ops s = parentTrace Block.at827.ops t := by
  public_regs s t

end Discv5.ENRDecode.X86_64
