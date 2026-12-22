import ImportedProofs.Secp256k1Sign.DatagramCopy
import ImportedProofs.Secp256k1Sign.DatagramStartARM64
import ImportedProofs.Secp256k1Sign.WhoCopyARM64

namespace Discv5.OnDatagram.ARM64

open Discv5.Copy.ARM64
open Discv5.OnWhoareyou.ARM64 (copy_effect copy_pair)
open Arm64
open Discv5.Imported.Secp256k1LiftX.ARM64 (SaveAccess)

set_option maxHeartbeats 5000000
set_option maxRecDepth 44000

structure MoveEntry (c : CopySite) (s : State) : Prop where
  ready : Entry s
  pc : s.pc = c.pc
  dst : destination s = c.dst
  src : source s = c.src
  length : size s = c.bytes
  stack : s.sp = c.stack
  link : continuation s = c.back

variable {c : CopySite} {s t : State}

theorem MoveEntry.pair (x : MoveEntry c s) (y : MoveEntry c t) :
    ∃ u v xs, Completed s u xs ∧ Completed t v xs ∧ xs.length ≤ 5 * c.bytes + 4 := by
  have pub : PublicEq s t := ⟨x.pc.trans y.pc.symm,x.dst.trans y.dst.symm,x.src.trans y.src.symm,
    x.length.trans y.length.symm,x.stack.trans y.stack.symm,x.link.trans y.link.symm⟩
  obtain ⟨u,v,xs,left,right,_,_,limit⟩ := copy_pair x.ready y.ready pub
  exact ⟨u,v,xs,left,right,by rwa [x.length] at limit⟩

theorem MoveEntry.result (x : MoveEntry c s) {xs} (run : Completed s t xs) :
    c.Written id s.mem.read8 t.mem.read8 ∧ t.pc = c.back ∧ t.sp = c.stack ∧
    t.status = .Running ∧ kept t = kept s ∧ (∀ e ∈ xs, Granted s e) ∧
    ∀ a, t.mem.perm a = s.mem.perm a := by
  have data := copy_effect x.ready run x.length
  rw [x.dst,x.src] at data
  have ok := _root_.ARM64.discv5_copy.equal
  have abi := ok.abi s t xs x.ready run
  have safe := ok.memorySafety s t xs x.ready run
  exact ⟨data,abi.1.trans x.link,(congrArg State.sp abi.2).trans x.stack,
    run.2.2,abi.2,safe.1,safe.2.2⟩

theorem endpoint_entry (b : Buffers) (l : LinkLayout) (s : State) (access : SaveAccess s)
    (ctx : s.readReg64 .x0 = b.scratch) (ev : s.readReg64 .x1 = b.event)
    (ready : Entry (toEndpoint l s)) :
    MoveEntry (b.fromSite (target l s.pc .copyEndpoint) (s.pc+52) (s.sp-96)) (toEndpoint l s) := by
  obtain ⟨pc,link,stack,_,_,dst,src,len,_,_⟩ := entry_shape l s access
  exact ⟨ready,pc,dst.trans (congrArg (· + 32) ctx),src.trans (congrArg (· + 16) ev),
    congrArg BitVec.toNat len,stack,link⟩

end Discv5.OnDatagram.ARM64
