import ImportedProofs.Secp256k1Sign.DatagramCopy
import ImportedProofs.Secp256k1Sign.DatagramStartX86_64
import ImportedProofs.Secp256k1Sign.WhoCopyX86_64

namespace Discv5.OnDatagram.X86_64

open Discv5.Copy.X86_64
open Discv5.OnWhoareyou.X86_64 (copy_effect copy_pair)
open X86

set_option maxHeartbeats 5000000
set_option maxRecDepth 44000

structure MoveEntry (c : CopySite) (g : Grants) (s : Cpu) : Prop where
  ready : Entry g s
  pc : s.rip = c.pc
  dst : s.regs.rdi = c.dst
  src : s.regs.rsi = c.src
  length : s.regs.rdx.toNat = c.bytes
  stack : s.regs.rsp = c.stack
  link : continuation s = c.back

variable {c : CopySite} {g f : Grants} {s t : Cpu}

theorem MoveEntry.pair (x : MoveEntry c g s) (y : MoveEntry c f t) :
    ∃ u v xs, Completed s u xs ∧ Completed t v xs ∧ xs.length = c.bytes + 4 := by
  have pub : PublicEq s t := ⟨x.pc.trans y.pc.symm,x.dst.trans y.dst.symm,x.src.trans y.src.symm,
    BitVec.eq_of_toNat_eq (x.length.trans y.length.symm),x.stack.trans y.stack.symm,x.link.trans y.link.symm⟩
  obtain ⟨u,v,xs,left,right,_,_,limit⟩ := copy_pair x.ready y.ready pub
  exact ⟨u,v,xs,left,right,by rwa [x.length] at limit⟩

theorem MoveEntry.result (x : MoveEntry c g s) {xs} (run : Completed s t xs) :
    c.Written id s.mem.read t.mem.read ∧ t.rip = c.back ∧ t.regs.rsp = c.stack + 8 ∧
    t.ms = none ∧ kept t = kept s ∧ ∀ e ∈ xs, Granted g s e := by
  have data := copy_effect x.ready run x.length
  rw [x.dst,x.src] at data
  have ok := _root_.X86_64.discv5_copy.equal
  have abi := ok.abi g s t xs x.ready run
  have safe := ok.memorySafety g s t xs x.ready run
  exact ⟨data,abi.2.2.trans x.link,abi.2.1.trans (congrArg (· + 8) x.stack),
    ((ok.termination g s x.ready).2.1 t xs run).1,abi.1,safe.1⟩

theorem endpoint_entry (b : Buffers) (l : LinkLayout) (s : Cpu) (live : s.ms = none)
    (entry : canonical (target l s.rip .copyEndpoint) = true)
    (ctx : s.regs.rdi = b.scratch) (ev : s.regs.rsi = b.event)
    (ready : Entry g (toEndpoint l s)) :
    MoveEntry (b.fromSite (target l s.rip .copyEndpoint) (s.rip+38) (s.regs.rsp-64)) g (toEndpoint l s) := by
  obtain ⟨pc,link,stack,_,_,dst,src,len,_,_⟩ := entry_shape l s live entry
  exact ⟨ready,pc,dst.trans (congrArg (· + 32) ctx),src.trans (congrArg (· + 16) ev),
    congrArg BitVec.toNat len,stack,link⟩

end Discv5.OnDatagram.X86_64
