import ImportedProofs.Discv5ENRDecode.X86PortCheck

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

open Rlp.Reference (Record)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000


variable {key value : Record}

open Discv5.Bucket.X86_64 (offset_in)
open Discv5.LoadBE.X86_64 (Access)

variable {n extent : Nat} {events : List Access} {e : Edge}

theorem Loaded.port_frame (l : Loaded base layout a e t u n events) (r : ScanState s t a off wire rows)
    (h : ParseMapping base layout a s extent off wire) (w : WireRights s a base layout off wire) :
    ScanState s u a off wire rows ∧ u.regs.get .r15 = t.regs.get .r15 ∧
    Unchanged t.mem u.mem (outputBase s) 3208 ∧ KeepsFrame s t.mem u.mem := by
  have frame := l.frame r.regs h
  have out : Unchanged t.mem u.mem (outputBase s) 3208 := by
    apply l.unchanged r.regs h.toClearRights
    intro i inside hit
    exact h.apartLink _ hit (offset_in h.outputValid inside)
  have cursor := congrArg (fun z : Regs => z.r15) l.returns.registers
  have ptr := congrArg (fun z : Regs => z.r13) l.returns.registers
  refine ⟨⟨l.root r.toAtRoot h, ptr.trans r.payload, ?_,
    (frame.locals.word (j := 40) (by decide)).trans r.signature, ?_⟩, cursor, out, frame⟩
  · rw [l.memory]
    exact r.bytes.push h w r.regs _
  · unfold outputRead
    rw [out.word (j := 72) (by decide)]
    exact r.seq

end Discv5.ENRDecode.X86_64
