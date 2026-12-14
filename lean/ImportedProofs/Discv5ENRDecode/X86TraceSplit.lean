import ImportedProofs.Discv5ENRDecode.X86TraceAppend
import ImportedProofs.Discv5ENRDecode.X86RootCheck
import ImportedProofs.Discv5ENRDecode.X86SignatureSetup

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


set_option maxRecDepth 24000
set_option maxHeartbeats 4500000

variable {s t u v : Cpu} {a b : Authority} {rows : Array Rlp.Reference.Record}


private theorem table_trace {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (rbp : s.regs.rbp = t.regs.rbp) (rsp : s.regs.rsp = t.regs.rsp) :
    parentTrace rootOps s = parentTrace rootOps t := by
  public_regs s t

private theorem kind_trace {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (r14 : s.regs.r14 = t.regs.r14) :
    parentTrace (Block.at118.ops.drop 5) s = parentTrace (Block.at118.ops.drop 5) t := by
  public_regs s t

theorem trace118 (l : ParseRegisters s t) (r : ParseRegisters u v)
    (tl : Table s t.mem rows) (tr : Table u v.mem rows)
    (gl : TableRights s a) (gr : TableRights u b)
    (pc : t.rip = v.rip) (sp : s.regs.rsp = u.regs.rsp) (scratch : s.regs.rsi = u.regs.rsi) :
    parentTrace Block.at118.ops t = parentTrace Block.at118.ops v := by
  have first := run_root_setup l tl gl
  have last := run_root_setup r tr gr
  change parentTrace (rootOps ++ Block.at118.ops.drop 5) t = parentTrace (rootOps ++ Block.at118.ops.drop 5) v
  rw [parent_split, parent_split, first.effect, last.effect]
  exact congrArg₂ List.append
    (table_trace l.live r.live pc (l.scratch.trans (scratch.trans r.scratch.symm))
      (l.stack.trans ((congrArg (· - 104#64) sp).trans r.stack.symm)))
    (kind_trace first.live last.live (congrArg (· + 22#64) pc)
      (congrArg (fun p : Val => p + 480#64 + 24#64) scratch))

def sigRead : List Instr := [⟨.mov .q (.reg .rcx) (.mem (baseAddress .rsp 40)), 5⟩]

theorem signature_split (r : ScanState s t a off wire rows) (g : TableRights s a) :
    execute sigRead t = signatureRow t ∧ (signatureRow t).regs.rcx = rowPtr s 1 := by
  have sp : t.regs.get .rsp = localBase s := r.regs.stack
  have first := run_load a t .rcx .rsp 40 5 r.regs.live (by rw [sp]; exact g.load 40 (by decide))
  refine ⟨first.effect, ?_⟩
  change t.mem.readSize .q (t.regs.get .rsp + 40#64) = _
  rw [sp]; exact r.signature

theorem signature_trace (sp : s.regs.rsp = t.regs.rsp) (pc : s.rip = t.rip) :
    parentTrace sigRead s = parentTrace sigRead t := by
  public_regs s t

end Discv5.ENRDecode.X86_64
