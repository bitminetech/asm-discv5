import Proofs.Discv5ShellOpenX86_64WindowsChildPeer

namespace Discv5.ShellOpen.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.Windows


open Discv5.ShellSend.X86_64.Linux (patchMemory patch_outside patch_readN patch_writeN)
open Discv5.ShellReceive.X86_64.Linux (patch ReadOutside WriteOutside signedByte load store lea Native fetch
  patch_write_byte patch_endpoint_instruction)

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

theorem patch_fetch_span {initial s : Cpu} {a : Val} {n : Nat}
    (byte : BitVec 8) (peer : Peer initial a) (code : FetchWithin initial s.rip n) :
    fetch (patch s a byte) n = fetch s n := by
  unfold fetch
  apply List.map_congr_left
  intro i listed
  apply congrArg UInt8.ofBitVec
  apply patch_outside
  intro same
  exact peer.1 (same ▸ code i (List.mem_range.mp listed))

open Discv5.Bucket.X86_64 (offset_in)

theorem patch_api {g ep initial a} (e : Entry g ep initial) (peer : Peer initial a)
    (b : BitVec 8) : api (patch initial a b) = api initial := by
  funext op
  apply patch_readN
  intro i fit eq
  exact (peer.2.2.2 op).2.1 (eq ▸ offset_in (e.iatValid op) fit)

theorem patch_import {g ep initial a s} (e : Entry g ep initial) (peer : Peer initial a)
    (b : BitVec 8) (op : Operation) (pc : s.rip = stub op initial.rip) (live : s.ms = none) :
    fetch (patch s a b) 6 = fetch s 6 ∧
    step (importInstruction (displacement op)) (patch s a b) =
      patch (step (importInstruction (displacement op)) s) a b := by
  constructor
  · unfold fetch
    apply List.map_congr_left
    intro i listed
    apply congrArg UInt8.ofBitVec
    apply patch_outside
    change s.rip + BitVec.ofNat 64 i ≠ a
    rw [pc]
    intro eq
    exact (peer.2.2.2 op).1 (eq ▸ offset_in (e.stubValid op) (List.mem_range.mp listed))
  · have rd : (patchMemory s.mem a b).readSize .q (s.rip + 6#64 + (displacement op - 6)) =
        s.mem.readSize .q (s.rip + 6#64 + (displacement op - 6)) := by
      rw [pc, BitVec.add_assoc, show 6#64 + (displacement op - 6) = displacement op by
        change 6#64 + (displacement op - 6#64) = _
        rw [BitVec.add_comm, BitVec.sub_add_cancel]]
      apply patch_readN
      intro i fit eq
      exact (peer.2.2.2 op).2.1 (eq ▸ offset_in (e.iatValid op) fit)
    simp [importInstruction, step, Cpu.stopped, live, Cpu.readOperand, Cpu.readMem, Ea.addr,
      Ea.offset, Cpu.setRipChecked, patch, rd]
    split <;> simp_all [Cpu.setRip, Cpu.halt, patch, Cpu.stopped]

theorem patch_link {g ep initial s a} (e : Entry g ep initial) (peer : Peer initial a)
    (b : BitVec 8) (stack : s.regs.rsp = initial.regs.rsp - 656) :
    continuation (patch s a b) = continuation s := by
  apply patch_readN
  apply peer_input peer
  intro i fit
  left
  simp only [patch, stack]
  have valid := e.regionsValid (frame initial.regs.rsp) (by simp)
  exact Discv5.Bucket.X86_64.offset_in valid (by change i < 8 at fit; change i < 656; omega)
end Discv5.ShellOpen.X86_64.Windows
