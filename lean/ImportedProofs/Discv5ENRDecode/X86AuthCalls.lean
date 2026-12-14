import ImportedProofs.Discv5ENRDecode.X86ContentStep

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

open Rlp.Reference (Record recordAt)
open Crypto.X86_64 (Event)
open Discv5.Hash.X86_64 (allEvents)

variable {base sha keccak : Val} {layout : LinkLayout} {sw kw : UInt32}
  {a b pointAuth verifyAuth : Authority} {s t u v w x y z : Cpu} {extent off : Nat}
  {wire : ByteArray} {rows : Array Record} {one two : List Event} {fuel : Nat}
  {e : Edge} {n : Nat}

set_option maxHeartbeats 3000000
set_option maxRecDepth 24000


theorem HashCall.same_events {src dst src' dst' : Val}
    (l : HashCall base layout a e sha keccak sw kw s t u src dst n one)
    (r : HashCall base layout b e sha keccak sw kw v w x src' dst' n two)
    (regs : s.regs = v.regs) (p : src = src') (q : dst = dst') :
    allEvents (hashBase base) sha keccak (e.enter layout base t) n one =
    allEvents (hashBase base) sha keccak (e.enter layout base w) n two := by
  refine _root_.X86_64.discv5_hash.equal.publicTrace _ _ _ _ _ _ _ _ _ _ _ _ ?_ l.run.execution r.run.execution
  have stack : callSlot s = callSlot v := by rw [callSlot, callSlot, regs]
  exact ⟨l.boundary.src.trans (p.trans r.boundary.src.symm), l.boundary.out.trans (q.trans r.boundary.out.symm),
    l.boundary.stack.trans (stack.trans r.boundary.stack.symm),
    (e.link base layout t).trans (e.link base layout w).symm, l.boundary.selector.trans r.boundary.selector.symm⟩

open Discv5.RLPHeader.X86_64 (Access)
variable {h k : List Access}

theorem HeaderRun.same_events
    (l : HeaderRun base layout a s t u wire rows h)
    (r : HeaderRun base layout b v w x wire rows k)
    (regs : s.regs = v.regs) (ls : ParseRegisters s t) (rs : ParseRegisters v w)
    (argsL : ContentReady s t wire rows) (argsR : ContentReady v w wire rows) : h = k := by
  refine _root_.X86_64.discv5_rlp_header.equal.publicTrace _ _ _ _ _ _ _ _ l.entry r.entry ?_
    l.completed r.completed
  have out : contentPtr s = contentPtr v := by simp only [contentPtr, workPtr, regs]
  have stack : t.regs.get .rsp = w.regs.get .rsp := by rw [ls.stack, rs.stack, regs]
  exact ⟨rfl, argsL.destination.trans (out.trans argsR.destination.symm), argsL.size.trans argsR.size.symm,
    argsL.tag.trans argsR.tag.symm, congrArg (fun x : Val => x - 8#64) stack,
    (Edge.header.link base layout t).trans (Edge.header.link base layout w).symm⟩

end Discv5.ENRDecode.X86_64
