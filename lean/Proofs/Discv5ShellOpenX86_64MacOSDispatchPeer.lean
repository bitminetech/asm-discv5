import Proofs.Discv5ShellOpenX86_64MacOSLoaderPeer

namespace Discv5.ShellOpen.X86_64.MacOS

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.MacOS
open Discv5.ShellReceive.X86_64.Linux (fetch)
open Discv5.ShellClose.X86_64.MacOS (ripJump)
open Discv5.Bucket.X86_64 (offset_in read_write_word writeN_outside read_word_unchanged)

set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

variable [host : Host] {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Clobbers} {i : Slot} {n : Nat} {log : List Receipt} {op : Operation}

open Discv5.ShellSend.X86_64.Linux (patchMemory patch_outside patch_readN patch_writeN)
open Discv5.ShellReceive.X86_64.Linux (ReadOutside WriteOutside)

variable {initial : Cpu} {a base stop sp : Val} {trace : List Observation}

theorem Dispatch.peer (outside : Peer initial a) (b : BitVec 8)
    (run : Dispatch base stop sp flags op s trace t) (safe : TraceWithin initial trace) :
    Dispatch base stop sp flags op (Discv5.ShellReceive.X86_64.Linux.patch s a b) trace (Discv5.ShellReceive.X86_64.Linux.patch t a b) := by
  cases run with
  | bound ready steps => exact .bound ready (steps.peer outside b safe)
  | @lazy t events pending steps attach =>
    have used : (Observation.resolve t.rip t.regs.rsp (pointer base op)
        (key base) (route .pinned op).index).Within initial :=
      safe _ (List.mem_append.mpr (.inr List.mem_cons_self))
    have read := peer_input outside used.2.2.1
    have write := peer_output outside used.2.2.2.1
    have same : Attached base sp op (Discv5.ShellReceive.X86_64.Linux.patch t a b) := by
      refine ⟨attach.live, attach.pc, attach.stack, ?_, ?_⟩
      · exact (patch_readN _ _ _ _ _ (fun i h => read i (by change i < 8 at h; omega))).trans attach.cookie
      · refine Eq.trans ?_ attach.index
        apply patch_readN
        intro i hi
        change i < 8 at hi
        rw [BitVec.add_assoc,show (8 : Val) = BitVec.ofNat 64 8 from rfl,← BitVec.ofNat_add]
        exact read _ (by omega)
    have endState : resolved base flags op (Discv5.ShellReceive.X86_64.Linux.patch t a b) = Discv5.ShellReceive.X86_64.Linux.patch (resolved base flags op t) a b := by
      have mem : (patchMemory t.mem a b).writeSize .q (pointer base op) (host.exportPC op) =
          patchMemory (t.mem.writeSize .q (pointer base op) (host.exportPC op)) a b :=
        patch_writeN _ _ _ _ _ _ write
      simp only [Discv5.ShellReceive.X86_64.Linux.patch, resolved, Discv5.ShellNow.X86_64.MacOS.Completion.finish, mem]
    rw [← endState]
    exact .lazy pending (steps.peer outside b (fun x h => safe x (List.mem_append.mpr (.inl h)))) same

end Discv5.ShellOpen.X86_64.MacOS
