import ImportedProofs.Discv5PacketEncode.ARM64ExitWords

namespace Discv5.PacketEncode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read32_agrees offset_in)

set_option maxHeartbeats 2200000
set_option maxRecDepth 26000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

open Discv5.Bucket.ARM64 (continuation)

noncomputable def successOps (p : Children) (s t : State) : LocalTrace :=
  (t,.moveWide .W64 .MOVZ .x0 0 0) :: finishTrace s (success t) p

structure SuccessExit (p : Children) (calls : CallWords) (f : Discv5.PacketEncode.Frame)
    (s t : State) (ops : LocalTrace) (out : State) : Prop where
  pc : Cursor s.pc calls 147 t
  stack : t.sp = f.workingSP
  path : Path s.pc calls t ops out
  trace : ops = successOps p s t

theorem SuccessExit.steps {ops} {t out : State}
    (run : SuccessExit p calls f s t ops out) : ops.length = 9 := by
  rw [run.trace]
  rfl

theorem return_success {t : State} (w : Workspace l f i text)
    (arch : f.isa = .arm64) (ptr : f.sp = s.sp)
    (entry : SaveEntry p calls s)
    (last : AtBody s.pc p calls l f i a text 147 t)
    (frame : ReturnFrame l f text (checkedState l s i).mem t.mem)
    (ready : Outputs t.mem l i a) :
    ∃ ops out, SuccessExit p calls f s t ops out ∧
      out.pc = continuation s ∧ out.sp = s.sp ∧ out.status = .Running ∧
      out.mem = t.mem ∧ out.readReg64 .x0 = 0#64 ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 30 →
        out.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      Ambient t out ∧ Outputs out.mem l i a ∧
      ReturnFrame l f text (checkedState l s i).mem out.mem := by
  have words := exit_words w arch ptr last frame
  have sp := last.stack
  rw [Frame.workingSP,Frame.privateSize,arch,ptr] at sp
  obtain ⟨out,path,pc,stack,live,mem,zero,regs,keep,platform⟩ :=
    success_return entry last.pc words sp
  exact ⟨_,out,⟨last.pc,last.stack,path,rfl⟩,pc,stack,live,mem,zero,regs,
    ⟨platform,keep,by rw [mem]; exact .refl _⟩,mem.symm ▸ ready,mem.symm ▸ frame⟩

end Discv5.PacketEncode.ARM64
