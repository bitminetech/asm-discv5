import Proofs.Discv5ShellOpenX86_64MacOSPeer

namespace Discv5.ShellOpen.X86_64.MacOS

open X86 Discv5.Baseline

variable [host : Host]
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.MacOS


open Discv5.ShellSend.X86_64.Linux (patchMemory patch_outside patch_readN patch_writeN)
open Discv5.ShellReceive.X86_64.Linux (ReadOutside WriteOutside signedByte load store lea Native fetch
  patch_write_byte patch_endpoint_instruction)

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

private theorem endpoint_image_patch {initial s : Cpu} {a : Val} (byte : BitVec 8)
    (peer : Peer initial a) (valid : (endpointText initial.rip).Valid) :
    Discv5.ShellEndpoint.X86_64.memoryImage .macos (endpointBase initial.rip) (Discv5.ShellReceive.X86_64.Linux.patch s a byte).mem =
      Discv5.ShellEndpoint.X86_64.memoryImage .macos (endpointBase initial.rip) s.mem := by
  unfold Discv5.ShellEndpoint.X86_64.memoryImage
  apply List.map_congr_left
  intro j member
  apply congrArg UInt8.ofBitVec
  apply patch_outside
  intro same
  exact peer.1 (.inr (.inr (.inl (same ▸ Discv5.Bucket.X86_64.offset_in valid (List.mem_range.mp member)))))

theorem endpoint_fetch_patch {initial s : Cpu} {a : Val} (byte : BitVec 8)
    (peer : Peer initial a) (valid : (endpointText initial.rip).Valid) :
    Discv5.ShellEndpoint.X86_64.fetch .macos (endpointBase initial.rip) (Discv5.ShellReceive.X86_64.Linux.patch s a byte) =
      Discv5.ShellEndpoint.X86_64.fetch .macos (endpointBase initial.rip) s := by
  unfold Discv5.ShellEndpoint.X86_64.fetch
  change (if _ then Discv5.ShellEndpoint.X86_64.decode
    ((Discv5.ShellEndpoint.X86_64.memoryImage .macos (endpointBase initial.rip) (Discv5.ShellReceive.X86_64.Linux.patch s a byte).mem).drop _)
    else none) = _
  rw [endpoint_image_patch byte peer valid]
  rfl

theorem endpoint_run_patch {initial s t : Cpu} {a stop : Val} {trace}
    (byte : BitVec 8) (peer : Peer initial a) (valid : (endpointText initial.rip).Valid)
    (run : Discv5.ShellEndpoint.X86_64.Completed .macos (endpointBase initial.rip) stop s trace t)
    (inside : TraceWithin initial (trace.map .endpoint)) :
    Discv5.ShellEndpoint.X86_64.Completed .macos (endpointBase initial.rip) stop
      (Discv5.ShellReceive.X86_64.Linux.patch s a byte) trace (Discv5.ShellReceive.X86_64.Linux.patch t a byte) := by
  induction run with
  | returned atReturn => exact .returned atReturn
  | @next s final instr tail live away fetched suffix ih =>
    have front : (Observation.endpoint (Discv5.ShellEndpoint.X86_64.observe s instr)).Within initial :=
      inside _ (by simp)
    obtain ⟨rd, wr⟩ := front.2.peer peer
    have nextFound : Discv5.ShellEndpoint.X86_64.fetch .macos (endpointBase initial.rip) (Discv5.ShellReceive.X86_64.Linux.patch s a byte) = some instr :=
      (endpoint_fetch_patch byte peer valid).trans fetched
    have newRun := ih (fun obs listed => inside obs (by simp only [List.map_cons, List.mem_cons]; exact .inr listed))
    unfold Discv5.ShellEndpoint.X86_64.fetch at fetched
    dsimp only at fetched
    split at fetched
    · obtain ⟨obsEq, stepEq⟩ := patch_endpoint_instruction s instr a byte _ fetched live rd wr
      have stepRun := Discv5.ShellEndpoint.X86_64.Completed.next (s := Discv5.ShellReceive.X86_64.Linux.patch s a byte) live away nextFound (stepEq.symm ▸ newRun)
      rwa [obsEq] at stepRun
    · cases fetched

omit host in
theorem patch_sockaddr_instruction (s : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8) (bs : List UInt8)
    (decoded : Discv5.ShellSockaddr.X86_64.decode bs = some instr) (live : s.ms = none)
    (rd : ReadOutside a (Discv5.ShellSockaddr.X86_64.observe s instr))
    (wr : WriteOutside a (Discv5.ShellSockaddr.X86_64.observe s instr)) :
    Discv5.ShellSockaddr.X86_64.observe (Discv5.ShellReceive.X86_64.Linux.patch s a byte) instr = Discv5.ShellSockaddr.X86_64.observe s instr ∧
    step instr (Discv5.ShellReceive.X86_64.Linux.patch s a byte) = Discv5.ShellReceive.X86_64.Linux.patch (step instr s) a byte := by
  unfold Discv5.ShellSockaddr.X86_64.decode at decoded
  split at decoded <;> cases decoded
  all_goals
    refine ⟨rfl, ?_⟩
    have read (p k) (eq : (Discv5.ShellSockaddr.X86_64.observe s _).read = some (p,k)) :
        (patchMemory s.mem a byte).readN p k = s.mem.readN p k :=
      patch_readN _ _ _ _ _ (rd p k eq)
    have write (p k) (eq : (Discv5.ShellSockaddr.X86_64.observe s _).write = some (p,k)) (v : Val) :
        (patchMemory s.mem a byte).writeN p v k = patchMemory (s.mem.writeN p v k) a byte :=
      patch_writeN _ _ _ _ _ _ (wr p k eq)
    simp [Discv5.ShellSockaddr.X86_64.observe,
      Discv5.ShellSockaddr.X86_64.memory, Ea.addr, Ea.offset, Regs.get, Size.bytes] at read write
    simp [step, live, Cpu.stopped, wellFormed2, Operand.isMem, Operand.locked, Cpu.setRip, Cpu.setReg,
      Cpu.push, Cpu.popValue, Cpu.setFlags, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand,
      Cpu.readMem, Cpu.writeMem, Cpu.undefBit, Oracle.draw, Regs.set, Regs.get, Value.writeView,
      Value.trunc, Size.mask, Ea.addr, Ea.offset, Cpu.setRipChecked, Cpu.halt,
      Discv5.ShellSockaddr.X86_64.cmp,
      Discv5.ShellSockaddr.X86_64.branch, Discv5.ShellSockaddr.X86_64.memory,
      Discv5.ShellSockaddr.X86_64.zeroRax, Discv5.ShellSockaddr.X86_64.setLength, Discv5.ShellReceive.X86_64.Linux.patch,
      Mem.readSize, Mem.writeSize, Size.bytes, read, write]
    <;> (repeat first | (split <;> simp_all [Cpu.halt, Cpu.setRipChecked, Discv5.ShellReceive.X86_64.Linux.patch]) | rfl)
  by_cases branch : Cc.ne.eval s.flags <;> simp [branch]
  split <;> simp_all

private theorem sockaddr_image_patch {initial s : Cpu} {a : Val} (byte : BitVec 8)
    (peer : Peer initial a) (valid : (sockaddrText initial.rip).Valid) :
    Discv5.ShellSockaddr.X86_64.memoryImage .macos (sockaddrBase initial.rip) (Discv5.ShellReceive.X86_64.Linux.patch s a byte).mem =
      Discv5.ShellSockaddr.X86_64.memoryImage .macos (sockaddrBase initial.rip) s.mem := by
  unfold Discv5.ShellSockaddr.X86_64.memoryImage
  apply List.map_congr_left
  intro j member
  apply congrArg UInt8.ofBitVec
  apply patch_outside
  intro same
  exact peer.1 (.inr (.inl (same ▸ Discv5.Bucket.X86_64.offset_in valid (List.mem_range.mp member))))

theorem sockaddr_fetch_patch {initial s : Cpu} {a : Val} (byte : BitVec 8)
    (peer : Peer initial a) (valid : (sockaddrText initial.rip).Valid) :
    Discv5.ShellSockaddr.X86_64.fetch .macos (sockaddrBase initial.rip) (Discv5.ShellReceive.X86_64.Linux.patch s a byte) =
      Discv5.ShellSockaddr.X86_64.fetch .macos (sockaddrBase initial.rip) s := by
  unfold Discv5.ShellSockaddr.X86_64.fetch
  change (if _ then Discv5.ShellSockaddr.X86_64.decode
    ((Discv5.ShellSockaddr.X86_64.memoryImage .macos (sockaddrBase initial.rip) (Discv5.ShellReceive.X86_64.Linux.patch s a byte).mem).drop _)
    else none) = _
  rw [sockaddr_image_patch byte peer valid]
  rfl

theorem sockaddr_run_patch {initial s t : Cpu} {a stop : Val} {trace}
    (byte : BitVec 8) (peer : Peer initial a) (valid : (sockaddrText initial.rip).Valid)
    (run : Discv5.ShellSockaddr.X86_64.Completed .macos (sockaddrBase initial.rip) stop s trace t)
    (inside : TraceWithin initial (trace.map .sockaddr)) :
    Discv5.ShellSockaddr.X86_64.Completed .macos (sockaddrBase initial.rip) stop
      (Discv5.ShellReceive.X86_64.Linux.patch s a byte) trace (Discv5.ShellReceive.X86_64.Linux.patch t a byte) := by
  induction run with
  | returned atReturn => exact .returned atReturn
  | @next s final instr tail live away fetched suffix ih =>
    have front : (Observation.sockaddr (Discv5.ShellSockaddr.X86_64.observe s instr)).Within initial :=
      inside _ (by simp)
    obtain ⟨rd, wr⟩ := front.2.peer peer
    have nextFound : Discv5.ShellSockaddr.X86_64.fetch .macos (sockaddrBase initial.rip) (Discv5.ShellReceive.X86_64.Linux.patch s a byte) = some instr :=
      (sockaddr_fetch_patch byte peer valid).trans fetched
    have newRun := ih (fun obs listed => inside obs (by simp only [List.map_cons, List.mem_cons]; exact .inr listed))
    unfold Discv5.ShellSockaddr.X86_64.fetch at fetched
    dsimp only at fetched
    split at fetched
    · obtain ⟨obsEq, stepEq⟩ := patch_sockaddr_instruction s instr a byte _ fetched live rd wr
      have stepRun := Discv5.ShellSockaddr.X86_64.Completed.next (s := Discv5.ShellReceive.X86_64.Linux.patch s a byte) live away nextFound (stepEq.symm ▸ newRun)
      rwa [obsEq] at stepRun
    · cases fetched
end Discv5.ShellOpen.X86_64.MacOS
