import ImportedProofs.Secp256k1Sign.SetupRISCV64

namespace Discv5.IDSign.RISCV64
open Crypto.Secp256k1.Sign.RISCV64
open Discv5.Imported.Secp256k1Sign.Supplier (AtSigner Writes status)
open Discv5.Imported.Secp256k1Sign.Supplier.RISCV64 (Ready same_path PublicAddresses)

set_option maxRecDepth 26000
set_option maxHeartbeats 3000000
attribute [local irreducible] IDSign.reference Crypto.Secp256k1.Sign.reference expected

variable {base} {layout : LinkLayout} {start : Address} {s t : Crypto.RISCV64.CPU} {x y : Input}

structure Launch (layout : LinkLayout) (start : Address) (s : Crypto.RISCV64.CPU) (x : Input)
    (c : SailCall base) : Prop where
  pc : s.pc = start + 0x5e#64
  input : AtSigner s.mem (s.reg 9) (s.reg 2 + 272#64) x
  call : c.cpu = entryStateAt layout start (prepared s)

structure Resumed (start : Address) (s : Crypto.RISCV64.CPU) (x : Input)
    (c : SailCall base) (out : Crypto.RISCV64.CPU) : Prop where
  pc : (translate out).pc = start + 0x70#64
  stack : (translate out).reg 2 = s.reg 2
  result : (translate out).reg 10 = BitVec.ofNat 64 (status (reference x))
  written : Writes c.cpu.mem (translate out).mem
    (s.reg 22) (out.reg 10) (reference x)

variable {c d : SailCall base}

theorem Launch.dispatches (h : Launch layout start s x c) :
    c.cpu.reg 1 = start + 0x68#64 ∧ c.cpu.reg 2 = s.reg 2 ∧
    c.cpu.reg 10 = s.reg 9 ∧ c.cpu.reg 11 = s.reg 2 + 272#64 ∧ c.cpu.reg 12 = s.reg 22 ∧
    c.cpu.mem = s.mem := by
  rw [h.call]
  exact (dispatch layout start s h.pc).2.2

theorem Launch.ready (h : Launch layout start s x c) : Ready c x := by
  unfold Ready
  rw [h.call]
  exact arguments_ready layout start s h.pc h.input

theorem Launch.resumed (h : Launch layout start s x c) {env trace out}
    (run : c.Execution env trace out) : Resumed start s x c out := by
  have post := run.2.2.1
  have args := h.dispatches
  obtain ⟨result,writes⟩ := translated_answer h.ready run
  rw [args.2.2.2.2.1] at writes
  have e := status_effect out
  refine ⟨?_,e.2.2.2.trans (post.stack.trans args.2.1),result,writes⟩
  rw [e.2.1,post.pc,args.1,BitVec.add_assoc]
  rfl

theorem launch_pair (a : Launch layout start s x c) (b : Launch layout start t y d)
    (left : c.Environment) (right : d.Environment)
    (stack : s.reg 2 = t.reg 2) (key : s.reg 9 = t.reg 9)
    (dst : s.reg 22 = t.reg 22)
    (release : status (reference x) = status (reference y)) :
    ∃ u v events, c.Execution left events u ∧ d.Execution right events v ∧
      Resumed start s x c u ∧ Resumed start t y d v ∧
      u.reg 10 = v.reg 10 := by
  have p := a.dispatches
  have q := b.dispatches
  have addresses : PublicAddresses c d := by
    exact ⟨p.2.1.trans (stack.trans q.2.1.symm),p.2.2.1.trans (key.trans q.2.2.1.symm),
      p.2.2.2.1.trans ((congrArg (· + 272#64) stack).trans q.2.2.2.1.symm),
      p.2.2.2.2.1.trans (dst.trans q.2.2.2.2.1.symm)⟩
  obtain ⟨u,v,events,h,k,_,_,rc⟩ := same_path c d left right x y a.ready b.ready addresses release
  exact ⟨u,v,events,h,k,a.resumed h,b.resumed k,rc⟩

end Discv5.IDSign.RISCV64
