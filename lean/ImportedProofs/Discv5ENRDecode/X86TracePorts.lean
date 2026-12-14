import ImportedProofs.Discv5ENRDecode.X86PublicRegs

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.P256.PointLoad.X86_64 (parentTrace)

set_option maxHeartbeats 4500000
set_option maxRecDepth 32000

theorem trace660 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (rsi : s.regs.rsi = t.regs.rsi)
    : parentTrace Block.at660.ops s = parentTrace Block.at660.ops t := by
  public_regs s t

theorem trace667 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (r11 : s.regs.r11 = t.regs.r11)
    : parentTrace Block.at667.ops s = parentTrace Block.at667.ops t := by
  public_regs s t

theorem trace675 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    : parentTrace Block.at675.ops s = parentTrace Block.at675.ops t := by
  public_regs s t

theorem trace685 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    : parentTrace Block.at685.ops s = parentTrace Block.at685.ops t := by
  public_regs s t

theorem trace690 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (r8 : s.regs.r8 = t.regs.r8)
    : parentTrace Block.at690.ops s = parentTrace Block.at690.ops t := by
  public_regs s t

theorem trace700 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    : parentTrace Block.at700.ops s = parentTrace Block.at700.ops t := by
  public_regs s t

theorem trace711 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (r12 : s.regs.r12 = t.regs.r12)
    : parentTrace Block.at711.ops s = parentTrace Block.at711.ops t := by
  public_regs s t

theorem trace727 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (r11 : s.regs.r11 = t.regs.r11)
    : parentTrace Block.at727.ops s = parentTrace Block.at727.ops t := by
  public_regs s t

theorem trace737 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    : parentTrace Block.at737.ops s = parentTrace Block.at737.ops t := by
  public_regs s t

end Discv5.ENRDecode.X86_64
