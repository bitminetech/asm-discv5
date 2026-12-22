import ImportedProofs.Secp256k1Sign.DatagramDispatchRISCV64
import ImportedProofs.Secp256k1Sign.DatagramDecoderRISCV64

namespace Discv5.OnDatagram.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxHeartbeats 8000000
set_option maxRecDepth 56000

open LeanRV64D

structure Selected (base sp : Word) (b : Buffers) (i : Input) (t u : CPU) : Prop where
  pc : u.pc = base + BitVec.ofNat 64 (offset (nextBlock i))
  mem : u.mem = afterStatus i t.mem b.scratch
  stack : u.reg 2 = sp
  ctx : u.reg 26 = b.scratch
  arg : ∀ d, reference i = some d → u.reg 10 = b.scratch

variable {l : LinkLayout} {base sp : Word} {b : Buffers} {i : Input} {s t u : CPU}

theorem Decoded.selected {g m} {a : DecodeEntry g (decodeSite l base b sp) i s m}
    {plan ops xs n} (run : Decoded a plan ops xs n t)
    (ctx : s.reg 26 = b.scratch) :
    Selected base sp b i t (decideRoute t) := by
  obtain ⟨ip,top,reg,code,flag⟩ := run.returned
  change t.reg 2 = sp at top
  have tag : Flag (decodeSite l base b (t.reg 2)) i t.mem := by rw [top]; exact flag
  obtain ⟨ip',mem,stack,root,arg⟩ :=
    branch_effect l base t ip (reg.trans ctx) code tag
  exact ⟨ip',mem,stack.trans top,root,arg⟩

theorem Selected.dropped (pass : Selected base sp b i t u) (bad : reference i = none) :
    u.pc = base+192 ∧ u.mem = t.mem := by
  have ip := pass.pc
  have keep := pass.mem
  rw [nextBlock,bad] at ip
  rw [afterStatus,bad] at keep
  exact ⟨ip,keep⟩

theorem Selected.called (pass : Selected base sp b i t u) {d : Delivery} (yes : reference i = some d)
    (l : LinkLayout) :
    let v := dispatchTo l base d.destination u
    v.pc = target l base d.destination.edge ∧ v.reg 10 = b.scratch ∧ v.reg 26 = b.scratch ∧
    v.reg 2 = sp ∧ v.reg 1 = resume base d.destination ∧
    v.mem = reset t.mem b.scratch := by
  have ip := pass.pc
  rw [nextBlock,yes] at ip
  obtain ⟨dst,back,mem,stack,root,arg⟩ :=
    dispatch_effect l base d.destination u ip
  rw [pass.mem,afterStatus,yes] at mem
  exact ⟨dst,arg.trans (pass.arg d yes),root.trans pass.ctx,stack.trans pass.stack,back,mem⟩

end Discv5.OnDatagram.RISCV64
