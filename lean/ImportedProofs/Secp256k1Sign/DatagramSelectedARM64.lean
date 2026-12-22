import ImportedProofs.Secp256k1Sign.DatagramDispatchARM64

namespace Discv5.OnDatagram.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.X25519.Mul.ARM64 (mov)
open Discv5.IDVerify.ARM64 (move_effect address_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 8000000
set_option maxRecDepth 56000

structure Selected (base sp : Word) (b : Buffers) (i : Input) (t u : State) : Prop where
  pc : u.pc = base + BitVec.ofNat 64 (offset (nextBlock i))
  mem : u.mem = afterStatus i t.mem b.scratch
  stack : u.sp = sp
  ctx : u.readReg64 (.gpr 28) = b.scratch
  arg : ∀ d, reference i = some d → u.readReg64 .x0 = b.scratch
  live : u.status = .Running

variable {l : LinkLayout} {base sp : Word} {b : Buffers} {i : Input} {s t u : State}

theorem Decoded.selected {g} {a : DecodeEntry g (decodeSite l base b sp) i s}
    {env tick xs} (run : Decoded a env tick xs t)
    (ctx : s.readReg64 (.gpr 28) = b.scratch)
    (access : t.readReg64 .x0 = 0#64 → MessageAccess (checkResult l t)) :
    Selected base sp b i t (decideRoute l t) := by
  obtain ⟨ip,top,live,code,reg,flag⟩ := run.returned
  change t.sp = sp at top
  have tag : Flag (decodeSite l base b t.sp) i t.mem := by rw [top]; exact flag
  obtain ⟨ip',mem,ok,stack,root,arg⟩ :=
    branch_effect l base t ip (reg.trans ctx) code tag access
  exact ⟨ip',mem,stack.trans top,root,arg,ok.trans live⟩

theorem Selected.dropped (pass : Selected base sp b i t u) (bad : reference i = none) :
    u.pc = base+216 ∧ u.mem = t.mem := by
  have ip := pass.pc
  have keep := pass.mem
  rw [nextBlock,bad] at ip
  rw [afterStatus,bad] at keep
  exact ⟨ip,keep⟩

theorem Selected.called (pass : Selected base sp b i t u) {d : Delivery} (yes : reference i = some d)
    (l : LinkLayout) :
    let v := dispatchTo l d.destination u
    v.pc = target l base d.destination.edge ∧ v.readReg64 .x0 = b.scratch ∧ v.readReg64 (.gpr 28) = b.scratch ∧
    v.sp = sp ∧ v.readReg64 .lr = resume base d.destination ∧
    v.mem = reset t.mem b.scratch ∧ v.status = .Running := by
  have ip := pass.pc
  rw [nextBlock,yes] at ip
  obtain ⟨dst,back,mem,stack,ok,root,arg⟩ :=
    dispatch_effect l base d.destination u ip
  rw [pass.mem,afterStatus,yes] at mem
  exact ⟨dst,arg.trans (pass.arg d yes),root.trans pass.ctx,stack.trans pass.stack,back,mem,ok.trans pass.live⟩

end Discv5.OnDatagram.ARM64
