import Proofs.Discv5ShellOpenX86_64WindowsImportPeer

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

theorem patch_edits {initial : Cpu} {a sp : Val} (b : BitVec 8) (c : Exchange)
    (m : Mem) (call : Call) (peer : Peer initial a) (safe : CallWithin initial sp call) :
    applyWrites (patchMemory m a b) (writes c call) =
      patchMemory (applyWrites m (writes c call)) a b := by
  have outside : ∀ z ∈ writes c call, a ≠ z.1 := by
    rintro ⟨p, v⟩ hit
    have allowed := writesInside _ _ hit
    cases call <;> simp only [Writable] at allowed <;> try contradiction
    · obtain ⟨i, rfl⟩ := allowed
      exact peer_output peer safe _ i.isLt
    · obtain ⟨i, rfl⟩ := allowed
      exact peer_output peer safe.2 _ i.isLt
    · rcases allowed with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact peer_output peer safe.1 _ i.isLt
      · exact peer_output peer safe.2.2 _ i.isLt
  unfold applyWrites
  generalize writes c call = edits at *
  induction edits generalizing m with
  | nil => rfl
  | cons z rest ih =>
    rw [List.foldl_cons, List.foldl_cons, patch_write_byte _ _ _ _ _ (outside z (by simp))]
    exact ih _ (fun i h => outside i (.tail _ h))

theorem patch_home {initial : Cpu} {a sp : Val} (b : BitVec 8) (regs : Completion)
    (m : Mem) (peer : Peer initial a) (safe : WritesSpan initial (sp + 8) 32) :
    regs.writeHome sp (patchMemory m a b) = patchMemory (regs.writeHome sp m) a b := by
  unfold Discv5.ShellNow.X86_64.Windows.Completion.writeHome
  generalize regs.homeWrites = items
  induction items generalizing m with
  | nil => rfl
  | cons item items ih =>
    obtain ⟨i,v⟩ := item
    simp only [List.foldl_cons, patch_write_byte _ _ _ _ _ (peer_output peer safe _ i.isLt)]
    exact ih _

theorem patch_call {initial s : Cpu} {a : Val} (b : BitVec 8) (op : Operation)
    (peer : Peer initial a) (safe : CallWithin initial s.regs.rsp (arguments s op)) :
    arguments (patch s a b) op = arguments s op := by
  cases op with
  | socket | close | startup | lastError | cleanup => rfl
  | setOption =>
    have rd := patch_readN s.mem a s.regs.r9 b 4 (peer_input peer safe.1)
    have arg := patch_readN s.mem a (s.regs.rsp + 40) b 4 (peer_input peer safe.2)
    simp only [arguments, patch, Mem.readSize, show Size.d.bytes = 4 from rfl, rd, arg]
  | ioctl =>
    have rd := patch_readN s.mem a s.regs.r8 b 4 (peer_input peer safe.1)
    simp only [arguments, patch, Mem.readSize, show Size.d.bytes = 4 from rfl, rd]
  | name =>
    have rd := patch_readN s.mem a s.regs.r8 b 4 (peer_input peer safe.2.1)
    simp only [arguments, patch, Mem.readSize, show Size.d.bytes = 4 from rfl, rd]
  | bind =>
    simp only [arguments, patch]
    congr 1
    apply List.map_congr_left
    intro i h
    apply congrArg UInt8.ofBitVec
    exact patch_outside _ _ _ _ (peer_input peer safe i (List.mem_range.mp h)).symm

theorem patch_resume {initial s : Cpu} {a : Val} (b : BitVec 8) (c : Exchange)
    (flags : Clobbers) (op : Operation) (old : Option UInt32) (peer : Peer initial a)
    (safe : CallWithin initial s.regs.rsp (arguments s op)) (read : ReadsSpan initial s.regs.rsp 8)
    (home : WritesSpan initial (s.regs.rsp + 8) 32) :
    resume c flags op old (patch s a b) = patch (resume c flags op old s) a b := by
  have link : (patchMemory s.mem a b).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp :=
    patch_readN _ _ _ _ _ (peer_input peer read)
  unfold resume
  rw [patch_call b op peer safe]
  simp only [patch, Discv5.ShellNow.X86_64.Windows.Completion.finish, link,
    patch_edits b c s.mem _ peer safe, patch_home b (flags op) _ peer home]


end Discv5.ShellOpen.X86_64.Windows
