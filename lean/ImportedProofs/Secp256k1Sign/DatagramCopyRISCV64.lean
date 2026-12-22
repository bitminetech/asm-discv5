import ImportedProofs.Secp256k1Sign.DatagramCopy
import ImportedProofs.Secp256k1Sign.DatagramStartRISCV64
import ImportedProofs.Secp256k1Sign.WhoCopyRISCV64

namespace Discv5.OnDatagram.RISCV64

open Discv5.Copy.RISCV64
open Discv5.OnWhoareyou.RISCV64 (copy_effect copy_pair)
open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxHeartbeats 5000000
set_option maxRecDepth 44000

structure MoveEntry (c : CopySite) (p : Placement) (s : RegisterMachine) : Prop where
  ready : Entry p c.pc s
  dst : Copy.RISCV64.pointer s = c.dst
  src : sourcePointer s = c.src
  length : (count s).toNat = c.bytes
  stack : s.regs.get? .x2 = some c.stack
  back : link s = c.back

variable {c : CopySite} {p : Placement} {s t : RegisterMachine}

theorem MoveEntry.pair (x : MoveEntry c p s) (y : MoveEntry c p t) :
    ∃ u v xs, Call c.pc s u xs ∧ Call c.pc t v xs ∧ xs.length = 7 * c.bytes + 2 := by
  have pub : SamePublic s t := ⟨x.dst.trans y.dst.symm,x.src.trans y.src.symm,
    x.length.trans y.length.symm,x.stack.trans y.stack.symm,x.back.trans y.back.symm⟩
  obtain ⟨u,v,xs,left,right,_,_,limit⟩ := copy_pair x.ready y.ready pub
  change xs.length = 7 * (count s).toNat + 2 at limit
  exact ⟨u,v,xs,left,right,by rwa [x.length] at limit⟩

theorem MoveEntry.result (x : MoveEntry c p s) {xs} (run : Call c.pc s t xs) :
    c.Written p.physical (virtualMemory p s) (virtualMemory p t) ∧
    t.regs.get? .PC = some c.back ∧ t.regs.get? .x2 = some c.stack ∧
    Kept s t ∧ RAMFrame p.ordinary s t ∧
    (∀ a ∈ xs.filterMap Copy.RISCV64.Access.read, (input s).Contains a ∧ p.readable a) ∧
    (∀ a ∈ xs.filterMap Copy.RISCV64.Access.write, (output s).Contains a ∧ p.writable a) := by
  have data := copy_effect x.ready run x.length
  rw [x.dst,x.src] at data
  have ok := _root_.RISCV64.discv5_copy.equal
  have abi := ok.abi p c.pc s t xs x.ready run
  have safe := ok.memorySafety p c.pc s t xs x.ready run
  exact ⟨data,abi.2.2.trans (congrArg some x.back),abi.2.1.trans x.stack,
    abi.1,safe.2.2.2.2,safe.2.1,safe.2.2.1⟩

private theorem reg_eq {z : Option Addr} {v : Addr} (eq : z.map id = some v) : z = some v := by
  rwa [Option.map_id] at eq

theorem endpoint_entry (b : Buffers) (l : LinkLayout) (u : CPU)
    (ctx : u.reg 10 = b.scratch) (ev : u.reg 11 = b.event)
    (view : RegistersAgree s (toEndpoint l u))
    (ready : Entry p (target l u.pc .copyEndpoint) s) :
    MoveEntry (b.fromSite (target l u.pc .copyEndpoint) (u.pc+48) (frameSP u)) p s := by
  obtain ⟨_,back,sp,_,_,dst,src,len,_⟩ := entry_shape l u
  refine ⟨ready,?_,?_,?_,?_,?_⟩
  · have h : s.regs.get? .x10 = some _ := reg_eq (view.gprs 10)
    rw [Copy.RISCV64.pointer,h,Option.getD_some]
    exact dst.trans (congrArg (· + 32) ctx)
  · have h : s.regs.get? .x11 = some _ := reg_eq (view.gprs 11)
    rw [sourcePointer,h,Option.getD_some]
    exact src.trans (congrArg (· + 16) ev)
  · have h : s.regs.get? .x12 = some _ := reg_eq (view.gprs 12)
    rw [count,h,Option.getD_some]
    exact congrArg BitVec.toNat len
  · exact (reg_eq (view.gprs 2)).trans (congrArg some sp)
  · have h : s.regs.get? .x1 = some _ := reg_eq (view.gprs 1)
    rw [link,h,Option.getD_some]
    exact back

end Discv5.OnDatagram.RISCV64
