import Proofs.Discv5ShellOpenX86_64MacOSNativePeer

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

omit host in
theorem loader_peer {ins : Instr} (form : LoaderInstruction ins) (live : s.ms = none)
    (b : BitVec 8) (rd : ReadOutside a (loaderAccess s ins)) (wr : WriteOutside a (loaderAccess s ins)) :
    loaderAccess (Discv5.ShellReceive.X86_64.Linux.patch s a b) ins = loaderAccess s ins ∧
      step ins (Discv5.ShellReceive.X86_64.Linux.patch s a b) = Discv5.ShellReceive.X86_64.Linux.patch (step ins s) a b := by
  cases form with
  | jump d =>
    have read : (patchMemory s.mem a b).readSize .q (s.rip + 6#64 + d) =
        s.mem.readSize .q (s.rip + 6#64 + d) :=
      patch_readN _ _ _ _ _ (rd _ _ rfl)
    refine ⟨rfl,?_⟩
    simp [step, Cpu.stopped, live, Cpu.readOperand, Cpu.readMem, Ea.addr,
      Ea.offset, Cpu.setRipChecked, Discv5.ShellReceive.X86_64.Linux.patch,read]
    split <;> simp_all [Cpu.halt]
  | branch d =>
    refine ⟨rfl,?_⟩
    simp [step,Cpu.stopped,live,Cpu.setRipChecked,Discv5.ShellReceive.X86_64.Linux.patch]
    split <;> simp_all [Cpu.halt]
  | cookie d =>
    refine ⟨rfl,?_⟩
    simp [step,Cpu.stopped,live,Discv5.ShellReceive.X86_64.Linux.patch,Cpu.setReg,Cpu.setRip,Ea.offset]
  | index | push =>
    have write (v : Val) : (patchMemory s.mem a b).writeSize .q (s.regs.rsp - 8#64) v =
        patchMemory (s.mem.writeSize .q (s.regs.rsp - 8#64) v) a b :=
      patch_writeN _ _ _ _ _ _ (wr _ _ rfl)
    refine ⟨rfl,?_⟩
    simp [step, Cpu.stopped, live, Discv5.ShellReceive.X86_64.Linux.patch, Cpu.setRip, Cpu.push, Cpu.readOperand, Cpu.getReg,
      Cpu.writeMem, Cpu.setReg, Regs.get, write]

theorem LoaderRun.peer {ns} (outside : Peer initial a) (b : BitVec 8)
    (run : LoaderRun stop ns s trace t) (safe : TraceWithin initial trace) :
    LoaderRun stop ns (Discv5.ShellReceive.X86_64.Linux.patch s a b) trace (Discv5.ShellReceive.X86_64.Linux.patch t a b) := by
  induction run with
  | done => exact .done _
  | @next ns s t u tr ins form live running dec retired tail ih =>
    have front : (Observation.loader (loaderAccess s ins)).Within initial := safe _ (.head _)
    obtain ⟨rd,wr⟩ := front.2.peer outside
    obtain ⟨obs,run⟩ := loader_peer form live b rd wr
    have code : FetchWithin initial s.rip ins.len := by cases form <;> exact front.1
    rw [← obs]
    exact .next ins form live running (by rw [patch_fetch_span b outside code,dec])
      (by rw [run,retired]) (ih (fun _ h => safe _ (.tail _ h)))

end Discv5.ShellOpen.X86_64.MacOS
