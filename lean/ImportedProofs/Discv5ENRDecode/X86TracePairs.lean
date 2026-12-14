import ImportedProofs.Discv5ENRDecode.X86TraceAppend

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.P256.PointLoad.X86_64 (parentTrace)

set_option maxHeartbeats 4500000
set_option maxRecDepth 32000

theorem trace391 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    : parentTrace Block.at391.ops s = parentTrace Block.at391.ops t := by
  public_regs s t

theorem trace397 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    : parentTrace Block.at397.ops s = parentTrace Block.at397.ops t := by
  public_regs s t

private theorem trace402Part0 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (rsp : s.regs.rsp = t.regs.rsp)
    : parentTrace ((Block.at402.ops.drop 0).take 2) s = parentTrace ((Block.at402.ops.drop 0).take 2) t := by
  public_regs s t

private theorem trace402Part1 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (rsp : s.regs.rsp = t.regs.rsp)
    : parentTrace (Block.at402.ops.drop 2) s = parentTrace (Block.at402.ops.drop 2) t := by
  public_regs s t

theorem trace402 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (rsp : s.regs.rsp = t.regs.rsp)
    : parentTrace Block.at402.ops s = parentTrace Block.at402.ops t := by
  change parentTrace (((Block.at402.ops.drop 0).take 2) ++ (Block.at402.ops.drop 2)) s =
    parentTrace (((Block.at402.ops.drop 0).take 2) ++ (Block.at402.ops.drop 2)) t
  rw [parent_split, parent_split]
  refine congrArg₂ List.append (trace402Part0 ls lt pc rsp) ?_
  apply trace402Part1 <;> public_regs s t

theorem trace430 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (rsp : s.regs.rsp = t.regs.rsp)
    : parentTrace Block.at430.ops s = parentTrace Block.at430.ops t := by
  public_regs s t

theorem trace448 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    : parentTrace Block.at448.ops s = parentTrace Block.at448.ops t := by
  public_regs s t

private theorem trace455Part0 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (r12 : s.regs.r12 = t.regs.r12)
    (r10 : s.regs.r10 = t.regs.r10)
    (rcx : s.regs.rcx = t.regs.rcx)
    : parentTrace ((Block.at455.ops.drop 0).take 5) s = parentTrace ((Block.at455.ops.drop 0).take 5) t := by
  public_regs s t

private theorem trace455Part1 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (r10 : s.regs.r10 = t.regs.r10)
    (rcx : s.regs.rcx = t.regs.rcx)
    : parentTrace ((Block.at455.ops.drop 5).take 2) s = parentTrace ((Block.at455.ops.drop 5).take 2) t := by
  public_regs s t

private theorem trace455Part2 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (rcx : s.regs.rcx = t.regs.rcx)
    : parentTrace (Block.at455.ops.drop 7) s = parentTrace (Block.at455.ops.drop 7) t := by
  public_regs s t

private theorem trace455Rest1 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (r10 : s.regs.r10 = t.regs.r10)
    (rcx : s.regs.rcx = t.regs.rcx)
    : parentTrace (Block.at455.ops.drop 5) s = parentTrace (Block.at455.ops.drop 5) t := by
  change parentTrace (((Block.at455.ops.drop 5).take 2) ++ (Block.at455.ops.drop 7)) s =
    parentTrace (((Block.at455.ops.drop 5).take 2) ++ (Block.at455.ops.drop 7)) t
  rw [parent_split, parent_split]
  refine congrArg₂ List.append (trace455Part1 ls lt pc r10 rcx) ?_
  apply trace455Part2 <;> public_regs s t

theorem trace455 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (r12 : s.regs.r12 = t.regs.r12)
    (r10 : s.regs.r10 = t.regs.r10)
    (rcx : s.regs.rcx = t.regs.rcx)
    : parentTrace Block.at455.ops s = parentTrace Block.at455.ops t := by
  change parentTrace (((Block.at455.ops.drop 0).take 5) ++ (Block.at455.ops.drop 5)) s =
    parentTrace (((Block.at455.ops.drop 0).take 5) ++ (Block.at455.ops.drop 5)) t
  rw [parent_split, parent_split]
  refine congrArg₂ List.append (trace455Part0 ls lt pc r12 r10 rcx) ?_
  apply trace455Rest1 <;> public_regs s t

theorem trace497 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    : parentTrace Block.at497.ops s = parentTrace Block.at497.ops t := by
  public_regs s t

theorem trace512 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    : parentTrace Block.at512.ops s = parentTrace Block.at512.ops t := by
  public_regs s t

theorem trace523 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (r10 : s.regs.r10 = t.regs.r10)
    : parentTrace Block.at523.ops s = parentTrace Block.at523.ops t := by
  public_regs s t

end Discv5.ENRDecode.X86_64
