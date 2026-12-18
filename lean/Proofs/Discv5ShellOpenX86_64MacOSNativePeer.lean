import Proofs.Discv5ShellOpenX86_64MacOSChildPeer

namespace Discv5.ShellOpen.X86_64.MacOS

open X86 Discv5.Baseline

variable [host : Host]
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.MacOS


open Discv5.ShellSend.X86_64.Linux (patchMemory patch_outside patch_readN patch_writeN)
open Discv5.ShellReceive.X86_64.Linux (ReadOutside WriteOutside signedByte load store lea fetch
  patch_write_byte patch_endpoint_instruction)

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

theorem patch_fetch_span {initial s : Cpu} {a : Val} {n : Nat}
    (byte : BitVec 8) (peer : Peer initial a) (code : FetchWithin initial s.rip n) :
    fetch (Discv5.ShellReceive.X86_64.Linux.patch s a byte) n = fetch s n := by
  unfold fetch
  apply List.map_congr_left
  intro i listed
  apply congrArg UInt8.ofBitVec
  apply patch_outside
  intro same
  exact peer.1 (same ▸ code i (List.mem_range.mp listed))

theorem patch_edits {initial : Cpu} {a : Val} (b : BitVec 8) (c : Exchange)
    (m : Mem) (call : Call) (peer : Peer initial a) (safe : CallWithin initial call) :
    applyWrites (patchMemory m a b) (writes c call) =
      patchMemory (applyWrites m (writes c call)) a b := by
  have outside : ∀ z ∈ writes c call, a ≠ z.1 := by
    rintro ⟨p, v⟩ hit
    obtain ⟨_,_,_,_,rfl,inside⟩ := writesInside c call hit
    rcases inside with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact peer_output peer safe.1 _ i.isLt
    · exact peer_output peer safe.2.2 _ i.isLt
  unfold applyWrites
  generalize writes c call = edits at *
  induction edits generalizing m with
  | nil => rfl
  | cons z rest ih =>
    rw [List.foldl_cons, List.foldl_cons, patch_write_byte _ _ _ _ _ (outside z (by simp))]
    exact ih _ (fun i h => outside i (.tail _ h))

theorem patch_call {initial s : Cpu} {a : Val} (b : BitVec 8) (op : Operation)
    (peer : Peer initial a) (safe : CallWithin initial (arguments s op)) :
    arguments (Discv5.ShellReceive.X86_64.Linux.patch s a b) op = arguments s op := by
  cases op with
  | errnoAddress | socket | close => rfl
  | setOption =>
    have rd := patch_readN s.mem a s.regs.rcx b 4 (peer_input peer safe)
    simp only [arguments, Discv5.ShellReceive.X86_64.Linux.patch, Mem.readSize, show Size.d.bytes = 4 from rfl, rd]
  | name =>
    have rd := patch_readN s.mem a s.regs.rdx b 4 (peer_input peer safe.2.1)
    simp only [arguments, Discv5.ShellReceive.X86_64.Linux.patch, Mem.readSize, show Size.d.bytes = 4 from rfl, rd]
  | bind =>
    simp only [arguments, Discv5.ShellReceive.X86_64.Linux.patch]
    congr 1
    apply List.map_congr_left
    intro i h
    apply congrArg UInt8.ofBitVec
    exact patch_outside _ _ _ _ (peer_input peer safe i (List.mem_range.mp h)).symm

theorem patch_resume {initial s : Cpu} {a : Val} (b : BitVec 8) (c : Exchange)
    (flags : Clobbers) (op : Operation) (peer : Peer initial a)
    (safe : CallWithin initial (arguments s op)) (read : ReadsSpan initial s.regs.rsp 8)
    (tls : WritesSpan initial host.tls 4) :
    resume c flags op (Discv5.ShellReceive.X86_64.Linux.patch s a b) = Discv5.ShellReceive.X86_64.Linux.patch (resume c flags op s) a b := by
  have link : (patchMemory s.mem a b).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp :=
    patch_readN _ _ _ _ _ (peer_input peer read)
  have store (m : Mem) (v : Val) : (patchMemory m a b).writeSize .d host.tls v =
      patchMemory (m.writeSize .d host.tls v) a b :=
    patch_writeN _ _ _ _ _ _ (peer_output peer tls)
  unfold resume
  rw [patch_call b op peer safe]
  simp only [Discv5.ShellReceive.X86_64.Linux.patch, Discv5.ShellNow.X86_64.MacOS.Completion.finish, link,
    patch_edits b c s.mem _ peer safe, store]

theorem patch_link {g ep initial s a} (e : Entry g ep initial) (peer : Peer initial a)
    (b : BitVec 8) (stack : s.regs.rsp = initial.regs.rsp - 208) :
    continuation (Discv5.ShellReceive.X86_64.Linux.patch s a b) = continuation s := by
  apply patch_readN
  apply peer_input peer
  intro i fit
  left
  simp only [Discv5.ShellReceive.X86_64.Linux.patch, stack]
  have valid := e.regionsValid (frame initial.regs.rsp) (by simp)
  exact Discv5.Bucket.X86_64.offset_in valid (by change i < 8 at fit; change i < 208; omega)
end Discv5.ShellOpen.X86_64.MacOS
