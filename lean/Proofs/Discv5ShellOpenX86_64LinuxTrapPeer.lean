import Proofs.Discv5ShellOpenX86_64LinuxChildPeer

namespace Discv5.ShellOpen.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.Linux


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

private theorem apply_patch (m : Mem) (p q a : Val) (b : BitVec 8)
    (w : Discv5.ShellOpen.Linux.Writes)
    (addr : ∀ i < 128, a ≠ p + BitVec.ofNat 64 i) (len : ∀ i < 4, a ≠ q + BitVec.ofNat 64 i) :
    applyWrites (patchMemory m a b) p q w = patchMemory (applyWrites m p q w) a b := by
  have outside : ∀ z ∈ w.patch ⟨p,q,0⟩, a ≠ z.1 := by
    intro z h
    rw [Discv5.ShellOpen.Linux.Writes.patch, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
      exact addr _ i.1.isLt
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
      exact len _ i.1.isLt
  unfold applyWrites
  generalize w.patch ⟨p,q,0⟩ = writes at *
  induction writes generalizing m with
  | nil => rfl
  | cons z rest ih =>
    rw [List.foldl_cons, List.foldl_cons, patch_write_byte _ _ _ _ _ (outside z (by simp))]
    exact ih _ (fun i h => outside i (.tail _ h))

theorem patch_call {initial s : Cpu} {a : Val} (b : BitVec 8) (op : Operation)
    (peer : Peer initial a) (safe : CallWithin initial (arguments s op)) :
    arguments (patch s a b) op = arguments s op := by
  cases op with
  | socket | close => rfl
  | setOption =>
    have rd := patch_readN s.mem a s.regs.r10 b 4 (peer_input peer safe)
    simp only [arguments, patch, Mem.readSize, show Size.d.bytes = 4 from rfl, rd]
  | name =>
    have rd := patch_readN s.mem a s.regs.rdx b 4 (peer_input peer safe.2.1)
    simp only [arguments, patch, Mem.readSize, show Size.d.bytes = 4 from rfl, rd]
  | bind =>
    simp only [arguments, patch]
    congr 1
    apply List.map_congr_left
    intro i h
    apply congrArg UInt8.ofBitVec
    exact patch_outside _ _ _ _ (peer_input peer safe i (List.mem_range.mp h)).symm

theorem patch_resume {initial s : Cpu} {a : Val} (b : BitVec 8) (c : Exchange)
    (flags : Operation → Val) (op : Operation) (peer : Peer initial a)
    (safe : CallWithin initial (arguments s op)) :
    resume c flags op (patch s a b) = patch (resume c flags op s) a b := by
  cases op with
  | socket | close | bind | setOption => rfl
  | name =>
    have comm := apply_patch s.mem _ _ a b c.writes (peer_output peer safe.1) (peer_output peer safe.2.2)
    simp only [resume, changes, Discv5.ShellReceive.X86_64.Linux.returnFromTrap, patch, comm]

theorem patch_link {g ep initial s a} (e : Entry g ep initial) (peer : Peer initial a)
    (b : BitVec 8) (stack : s.regs.rsp = initial.regs.rsp - 208) :
    continuation (patch s a b) = continuation s := by
  apply patch_readN
  apply peer_input peer
  intro i fit
  left
  simp only [patch, stack]
  have valid := e.regionsValid (frame initial.regs.rsp) (by simp)
  exact Discv5.Bucket.X86_64.offset_in valid (by change i < 8 at fit; change i < 208; omega)
end Discv5.ShellOpen.X86_64.Linux
