import ImportedProofs.Discv5ENRDecode.X86PublicRegs

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.P256.PointLoad.X86_64 (parentTrace)

set_option maxHeartbeats 4500000
set_option maxRecDepth 32000

theorem trace833 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (rsi : s.regs.rsi = t.regs.rsi)
    (r11 : s.regs.r11 = t.regs.r11)
    : parentTrace Block.at833.ops s = parentTrace Block.at833.ops t := by
  public_regs s t

theorem trace842 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (rsi : s.regs.rsi = t.regs.rsi)
    (r11 : s.regs.r11 = t.regs.r11)
    : parentTrace Block.at842.ops s = parentTrace Block.at842.ops t := by
  public_regs s t

theorem trace852 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    : parentTrace Block.at852.ops s = parentTrace Block.at852.ops t := by
  public_regs s t

theorem trace862 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    : parentTrace Block.at862.ops s = parentTrace Block.at862.ops t := by
  public_regs s t

theorem trace880 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (rsp : s.regs.rsp = t.regs.rsp)
    : parentTrace Block.at880.ops s = parentTrace Block.at880.ops t := by
  public_regs s t

theorem trace886 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (rsp : s.regs.rsp = t.regs.rsp)
    : parentTrace Block.at886.ops s = parentTrace Block.at886.ops t := by
  public_regs s t

theorem trace902 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (rax : s.regs.rax = t.regs.rax)
    (r14 : s.regs.r14 = t.regs.r14)
    : parentTrace Block.at902.ops s = parentTrace Block.at902.ops t := by
  public_regs s t

theorem trace917 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (rsp : s.regs.rsp = t.regs.rsp)
    : parentTrace Block.at917.ops s = parentTrace Block.at917.ops t := by
  public_regs s t

theorem trace929 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (rsp : s.regs.rsp = t.regs.rsp)
    (r12 : s.regs.r12 = t.regs.r12)
    : parentTrace Block.at929.ops s = parentTrace Block.at929.ops t := by
  public_regs s t

end Discv5.ENRDecode.X86_64
