import ImportedProofs.Discv5PacketEncode.X86_64ExitWords

namespace Discv5.PacketEncode.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_write_word writeN_outside offset_in)
open Discv5.Copy.X86_64 (Grants)

set_option maxHeartbeats 3400000
set_option maxRecDepth 26000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

open Crypto.X86_64 (byteView)

variable {l : Layout} {i : Input} {g : Grants}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

open Discv5.NodeAdd.X86_64 (continuation Nonvolatile)

noncomputable def successOps (s t : Cpu) : LocalTrace :=
  let u := successZero t
  [(t,⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩),(u,⟨.jmp (.rel 5),2⟩)] ++
    finishTrace s (u.setRip (sitePC s.rip 147))

structure SuccessExit (p : Children) (calls : CallWords) (f : Discv5.PacketEncode.Frame)
    (s t : Cpu) (ops : LocalTrace) (out : Cpu) : Prop where
  pc : Cursor s.rip calls 144 t
  stack : t.regs.rsp = f.workingSP
  path : Path s.rip t ops out
  trace : ops = successOps s t

theorem SuccessExit.steps {ops} {t out : Cpu}
    (run : SuccessExit p calls f s t ops out) : ops.length = 10 := by
  rw [run.trace]
  rfl

theorem return_success {t : Cpu} (w : Workspace l f i text)
    (arch : f.isa = .x86_64) (ptr : f.sp = s.regs.rsp)
    (entry : SaveEntry p calls s)
    (allowed : canonical (sitePC s.rip 147) = true)
    (canon : canonical (continuation s) = true)
    (last : AtBody s.rip p calls g l f i a text 144 t)
    (frame : ReturnFrame l f text (byteView (checkedState l s i).mem) (byteView t.mem))
    (ready : Outputs (byteView t.mem) l i a) :
    ∃ ops out, SuccessExit p calls f s t ops out ∧
      out.rip = continuation s ∧ out.regs.rsp = s.regs.rsp + 8#64 ∧ out.ms = none ∧
      out.mem = t.mem ∧ out.regs.rax = 0#64 ∧ Nonvolatile s out ∧
      Ambient t out ∧ Outputs (byteView out.mem) l i a ∧
      ReturnFrame l f text (byteView (checkedState l s i).mem) (byteView out.mem) := by
  obtain ⟨saved,link⟩ := exit_words w entry arch ptr frame
  let u := (successZero t).setRip (sitePC s.rip 147)
  obtain ⟨path,next,zero,mem,heldSP⟩ := success_path entry.relocations last.pc allowed
  have sp : u.regs.rsp = (stack s).base := by
    rw [show u.regs.rsp = t.regs.rsp from heldSP,last.stack,Frame.workingSP,Frame.privateSize,arch,ptr]
    rfl
  obtain ⟨run,pc,ret,live,same,code,regs,platform⟩ := finish entry next sp
    (by rw [mem]; exact saved) canon (by rw [mem]; exact link)
  have keep : Ambient t u := by
    unfold u successZero
    rw [step_xor_reg_reg .d .rax .rax last.pc.live]
    rfl
  have stable := same.trans mem
  exact ⟨_,_,⟨last.pc,last.stack,path.append run,rfl⟩,pc,ret,live,stable,code.trans zero,regs,
    keep.trans platform,by rw [stable]; exact ready,by rw [stable]; exact frame⟩

end Discv5.PacketEncode.X86_64
