import ImportedProofs.Discv5ENRDecode.X86TraceAppend

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.P256.PointLoad.X86_64 (parentTrace)

set_option maxHeartbeats 4500000
set_option maxRecDepth 32000

theorem trace161 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (r14 : s.regs.r14 = t.regs.r14)
    : parentTrace Block.at161.ops s = parentTrace Block.at161.ops t := by
  public_regs s t

theorem trace175 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (rcx : s.regs.rcx = t.regs.rcx)
    : parentTrace Block.at175.ops s = parentTrace Block.at175.ops t := by
  public_regs s t

private theorem trace186Part0 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (rsp : s.regs.rsp = t.regs.rsp)
    : parentTrace ((Block.at186.ops.drop 0).take 1) s = parentTrace ((Block.at186.ops.drop 0).take 1) t := by
  public_regs s t

private theorem trace186Part1 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (rsp : s.regs.rsp = t.regs.rsp)
    : parentTrace (Block.at186.ops.drop 1) s = parentTrace (Block.at186.ops.drop 1) t := by
  public_regs s t

theorem trace186 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (rsp : s.regs.rsp = t.regs.rsp)
    : parentTrace Block.at186.ops s = parentTrace Block.at186.ops t := by
  change parentTrace (((Block.at186.ops.drop 0).take 1) ++ (Block.at186.ops.drop 1)) s =
    parentTrace (((Block.at186.ops.drop 0).take 1) ++ (Block.at186.ops.drop 1)) t
  rw [parent_split, parent_split]
  refine congrArg₂ List.append (trace186Part0 ls lt pc rsp) ?_
  apply trace186Part1 <;> public_regs s t

theorem trace202 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (r14 : s.regs.r14 = t.regs.r14)
    : parentTrace Block.at202.ops s = parentTrace Block.at202.ops t := by
  public_regs s t

theorem trace216 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (rcx : s.regs.rcx = t.regs.rcx)
    : parentTrace Block.at216.ops s = parentTrace Block.at216.ops t := by
  public_regs s t

theorem trace237 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    : parentTrace Block.at237.ops s = parentTrace Block.at237.ops t := by
  public_regs s t

theorem trace242 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (rdi : s.regs.rdi = t.regs.rdi)
    : parentTrace Block.at242.ops s = parentTrace Block.at242.ops t := by
  public_regs s t

theorem trace256 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (r12 : s.regs.r12 = t.regs.r12)
    (rsp : s.regs.rsp = t.regs.rsp)
    : parentTrace Block.at256.ops s = parentTrace Block.at256.ops t := by
  public_regs s t

theorem trace295 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (rsp : s.regs.rsp = t.regs.rsp)
    : parentTrace Block.at295.ops s = parentTrace Block.at295.ops t := by
  public_regs s t

end Discv5.ENRDecode.X86_64
