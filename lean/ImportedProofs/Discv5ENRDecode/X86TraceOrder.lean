import ImportedProofs.Discv5ENRDecode.X86PublicRegs

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.P256.PointLoad.X86_64 (parentTrace)

set_option maxHeartbeats 4500000
set_option maxRecDepth 32000

theorem trace305 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    : parentTrace Block.at305.ops s = parentTrace Block.at305.ops t := by
  public_regs s t

theorem trace312 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (rcx : s.regs.rcx = t.regs.rcx)
    (r14 : s.regs.r14 = t.regs.r14)
    : parentTrace Block.at312.ops s = parentTrace Block.at312.ops t := by
  public_regs s t

theorem trace325 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (rcx : s.regs.rcx = t.regs.rcx)
    (rsp : s.regs.rsp = t.regs.rsp)
    : parentTrace Block.at325.ops s = parentTrace Block.at325.ops t := by
  public_regs s t

theorem trace346 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (rsp : s.regs.rsp = t.regs.rsp)
    : parentTrace Block.at346.ops s = parentTrace Block.at346.ops t := by
  public_regs s t

theorem trace353 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    : parentTrace Block.at353.ops s = parentTrace Block.at353.ops t := by
  public_regs s t

theorem trace358 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    : parentTrace Block.at358.ops s = parentTrace Block.at358.ops t := by
  public_regs s t

theorem trace363 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    : parentTrace Block.at363.ops s = parentTrace Block.at363.ops t := by
  public_regs s t

theorem trace368 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    : parentTrace Block.at368.ops s = parentTrace Block.at368.ops t := by
  public_regs s t

theorem trace377 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (rdi : s.regs.rdi = t.regs.rdi)
    (rcx : s.regs.rcx = t.regs.rcx)
    (rsi : s.regs.rsi = t.regs.rsi)
    : parentTrace Block.at377.ops s = parentTrace Block.at377.ops t := by
  public_regs s t

end Discv5.ENRDecode.X86_64
