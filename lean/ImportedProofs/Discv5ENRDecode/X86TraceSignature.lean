import ImportedProofs.Discv5ENRDecode.X86TraceSplit

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)


set_option maxRecDepth 28000
set_option maxHeartbeats 5000000

variable {s t u v : Cpu} {a b : Authority} {rows : Array Rlp.Reference.Record}
    {off : Nat} {wire : ByteArray}

private theorem tail994 (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (rcx : s.regs.rcx = t.regs.rcx) :
    parentTrace (Block.at994.ops.drop 1) s = parentTrace (Block.at994.ops.drop 1) t := by
  public_regs s t

theorem trace994 (l : ScanState s t a off wire rows) (r : ScanState u v b off wire rows)
    (gl : TableRights s a) (gr : TableRights u b) (pc : t.rip = v.rip)
    (sp : s.regs.rsp = u.regs.rsp) (scratch : s.regs.rsi = u.regs.rsi) :
    parentTrace Block.at994.ops t = parentTrace Block.at994.ops v := by
  obtain ⟨first, src⟩ := signature_split l gl
  obtain ⟨last, dst⟩ := signature_split r gr
  have stack := l.regs.stack.trans ((congrArg (· - 104#64) sp).trans r.regs.stack.symm)
  have same : rowPtr s 1 = rowPtr u 1 :=
    congrArg (fun p : Val => p + 480#64 + BitVec.ofNat 64 (24 + 32 * 1)) scratch
  change parentTrace (sigRead ++ Block.at994.ops.drop 1) t = parentTrace (sigRead ++ Block.at994.ops.drop 1) v
  rw [parent_split, parent_split, first, last]
  exact congrArg₂ List.append (signature_trace stack pc)
    (tail994 l.regs.live r.regs.live (congrArg (· + 5#64) pc) (src.trans (same.trans dst.symm)))

private theorem trace1020Part0 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (rcx : s.regs.rcx = t.regs.rcx)
    (r14 : s.regs.r14 = t.regs.r14)
    (rsp : s.regs.rsp = t.regs.rsp)
    : parentTrace ((Block.at1020.ops.drop 1).take 2) s = parentTrace ((Block.at1020.ops.drop 1).take 2) t := by
  public_regs s t

private theorem trace1020Part1 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (r14 : s.regs.r14 = t.regs.r14)
    (rsp : s.regs.rsp = t.regs.rsp)
    : parentTrace ((Block.at1020.ops.drop 3).take 3) s = parentTrace ((Block.at1020.ops.drop 3).take 3) t := by
  public_regs s t

private theorem trace1020Part2 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (rsp : s.regs.rsp = t.regs.rsp)
    : parentTrace (Block.at1020.ops.drop 6) s = parentTrace (Block.at1020.ops.drop 6) t := by
  public_regs s t

private theorem trace1020Rest1 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (r14 : s.regs.r14 = t.regs.r14)
    (rsp : s.regs.rsp = t.regs.rsp)
    : parentTrace (Block.at1020.ops.drop 3) s = parentTrace (Block.at1020.ops.drop 3) t := by
  change parentTrace (((Block.at1020.ops.drop 3).take 3) ++ (Block.at1020.ops.drop 6)) s =
    parentTrace (((Block.at1020.ops.drop 3).take 3) ++ (Block.at1020.ops.drop 6)) t
  rw [parent_split, parent_split]
  refine congrArg₂ List.append (trace1020Part1 ls lt pc r14 rsp) ?_
  apply trace1020Part2 <;> public_regs s t

private theorem tail1020 {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (rcx : s.regs.rcx = t.regs.rcx)
    (r14 : s.regs.r14 = t.regs.r14)
    (rsp : s.regs.rsp = t.regs.rsp)
    : parentTrace (Block.at1020.ops.drop 1) s = parentTrace (Block.at1020.ops.drop 1) t := by
  change parentTrace (((Block.at1020.ops.drop 1).take 2) ++ (Block.at1020.ops.drop 3)) s =
    parentTrace (((Block.at1020.ops.drop 1).take 2) ++ (Block.at1020.ops.drop 3)) t
  rw [parent_split, parent_split]
  refine congrArg₂ List.append (trace1020Part0 ls lt pc rcx r14 rsp) ?_
  apply trace1020Rest1 <;> public_regs s t

theorem trace1020 (l : ScanState s t a off wire rows) (r : ScanState u v b off wire rows)
    (gl : TableRights s a) (gr : TableRights u b) (pc : t.rip = v.rip)
    (sp : s.regs.rsp = u.regs.rsp) (scratch : s.regs.rsi = u.regs.rsi) :
    parentTrace Block.at1020.ops t = parentTrace Block.at1020.ops v := by
  obtain ⟨first, src⟩ := signature_split l gl
  obtain ⟨last, dst⟩ := signature_split r gr
  have stack := l.regs.stack.trans ((congrArg (· - 104#64) sp).trans r.regs.stack.symm)
  have same : rowPtr s 1 = rowPtr u 1 :=
    congrArg (fun p : Val => p + 480#64 + BitVec.ofNat 64 (24 + 32 * 1)) scratch
  change parentTrace (sigRead ++ Block.at1020.ops.drop 1) t = parentTrace (sigRead ++ Block.at1020.ops.drop 1) v
  rw [parent_split, parent_split, first, last]
  exact congrArg₂ List.append (signature_trace stack pc)
    (tail1020 l.regs.live r.regs.live (congrArg (· + 5#64) pc) (src.trans (same.trans dst.symm))
      (l.root.trans ((congrArg (fun p : Val => p + 480#64 + 24#64) scratch).trans r.root.symm)) stack)

end Discv5.ENRDecode.X86_64
