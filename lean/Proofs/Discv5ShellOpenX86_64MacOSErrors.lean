import Proofs.Discv5ShellOpenX86_64MacOSScratch

namespace Discv5.ShellOpen.X86_64.MacOS

open X86 Discv5.Baseline

variable [host : Host]
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.MacOS

variable {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Clobbers} {i : Slot} {n : Nat} {log : List Receipt}

open Discv5.ShellClose.Linux (Socket)
open Discv5.ShellClose.Windows (ResourceState)

variable {owner : Nat} {resources : ResourceState}

def Complete (ep : UDPEndpoint) (s : Cpu) (c : Exchange) (flags : Clobbers)
    (out : Output) (log : List Receipt) : Prop :=
  ∃ t, Path ep s c flags t (resultView ep out) 76 224 log

def Done (ep : UDPEndpoint) (s : Cpu) (c : Exchange) (flags : Clobbers) : Prop :=
  Complete ep s c flags (reference .macos ep c.replies).output (nativeTrace (scratch s) ep c)

theorem report (e : Entry g ep s) (p : Path ep s c flags t (initialized ep) 75 n log)
    (err : Val) (value : t.regs.r14 = err) (fit : n + 1 ≤ 224) :
    Complete ep s c flags (failure err).output log := by
  have done := p.storeCell e 76 .error .r12 16 (.reg .r14) 5 err rfl rfl rfl
    (by change t.regs.r14 &&& BitVec.allOnes 64 = _; rw [BitVec.and_allOnes, value])
    (congrArg (· + _) p.work.event) rfl rfl rfl rfl rfl rfl
  have same : putCell (initialized ep) .error err = resultView ep (failure err).output := by
    funext i
    cases i <;> rfl
  rw [same] at done
  exact ⟨_, done.weaken fit⟩


open Discv5.ShellReceive.X86_64.Linux (load)
open Discv5.ShellSend.X86_64.Windows (lowWord_mask)
open Discv5.ShellOpen.Linux (allocated)

def Errno (t : Cpu) := (t.mem.readSize .d host.tls).truncate 32

theorem readTLS (s t : Cpu) (c : Exchange) (flags : Clobbers) (op : Operation) :
    Errno (finish s t c flags op) = errno c op := by
  unfold Errno
  rw [show (finish s t c flags op).mem = (edited s t c flags op).mem.writeSize .d host.tls
    ((errno c op).zeroExtend 64) from rfl,storedDword]
  simp [BitVec.truncate,BitVec.zeroExtend,BitVec.setWidth_setWidth_of_le]

theorem Path.readError (p : Path ep s c flags t v i n log) (e : Entry g ep s)
    (j : Slot) (err : UInt32) (tls : TLS t) (code : Errno t = err.toBitVec)
    (meaning : instruction i = ⟨load .d .r14 .r15 0, 3⟩ := by rfl)
    (offset : offsets[i.val]! + 3 = offsets[j.val]! := by rfl)
    (width : widths[i.val]! = 3 := by rfl)
    (rd : (layout ep s).read i.val = some (host.tls, 4) := by rfl)
    (wr : (layout ep s).write i.val = none := by rfl)
    (user : regular i.val = true := by rfl)
    (succ : next (layout ep s) c.replies i.val = j.val := by rfl) :
    Path ep s c flags (moved t .r14 (errorWord err) 3) v j (n+1) log := by
  let u := moved t .r14 (errorWord err) 3
  refine p.advance e j _ meaning ?_ (p.work.same (u := u) p.work.live rfl rfl rfl rfl rfl)
    (p.stride j 3 offset) ?_ (AccessWithin.readOnly rd wr
      (fun _ hi => sysRead ⟨_,tlsMember s,systemInside e (tlsMember s) hi⟩)) user succ (fun _ _ => rfl)
  · change (t.mem.readSize .d host.tls).setWidth 32 = err.toBitVec at code
    unfold TLS at tls
    simp [step, Cpu.stopped, p.work.live, wellFormed2, Operand.isMem, Cpu.writeOperand,
      Cpu.readOperand, moved, load, Discv5.ShellSend.X86_64.memoryOperand, Cpu.setReg,
      Ea.addr, Ea.offset, Regs.get, tls, Cpu.readMem, Value.writeView, Value.trunc,
      Size.mask, lowWord_mask, code, errorWord]
  · change Access.mk t.rip 3 (some (t.regs.r15 + 0#64 + 0#64, 4)) none = _
    unfold TLS at tls
    rw [p.pc, BitVec.add_zero, BitVec.add_zero, tls, projected, width, rd, wr]; rfl

theorem cleanup (e : Entry g ep s) (p : Path ep s c flags t (initialized ep) 70 n log)
    (fd : t.regs.r13 = (allocated c.replies).fd)
    (err : UInt32) (tls : TLS t) (code : Errno t = err.toBitVec)
    (unused : .close ∉ visited log) (fit : n + 13 ≤ 224) :
    Complete ep s c flags (failure (errorWord err)).output (log ++ [record s ep c .close]) := by
  have a := p.readError e 71 err tls code
  have b := a.move e 72 (.mov .d (.reg .rdi) (.reg .r13)) 3 .rdi _ rfl
    (descriptorArg _ a.work.live)
  have call := b.issue .close e unused (by
    rw [arguments,gate_rdi]
    change Call.close (((t.regs.r13.truncate 32).zeroExtend 64).truncate 32) = _
    rw [fd]; simp [asked,request,BitVec.truncate,BitVec.zeroExtend,BitVec.setWidth_setWidth_of_le])
  have next := call.jump e 75 3 2
  apply report e next (errorWord err) _ fit
  exact gate_r14 s _ flags .close

end Discv5.ShellOpen.X86_64.MacOS
