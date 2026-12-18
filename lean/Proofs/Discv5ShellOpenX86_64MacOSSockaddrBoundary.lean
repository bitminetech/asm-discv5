import Proofs.Discv5ShellOpenX86_64MacOSSockaddrEntry

namespace Discv5.ShellOpen.X86_64.MacOS

open X86 Discv5.Baseline

variable [host : Host]
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.MacOS

open Discv5.Bucket.X86_64 (offset_in)
open Discv5.ShellSockaddr.X86_64 (Completed)

set_option maxRecDepth 5000

variable {g : Grants} {ep : UDPEndpoint} {s child after : Cpu}

omit host in
theorem childInput (src : child.regs.rdi = s.regs.rdi) :
    Discv5.ShellSockaddr.X86_64.inputRegion child = input s := by
  change (⟨child.regs.rdi, 32⟩ : Region) = _
  rw [src]; rfl

theorem sockaddrEntry (e : Entry g ep s) (stable : Frame s child) (live : child.ms = none)
    (pc : child.rip = sockaddrBase s.rip) (sp : child.regs.rsp = s.regs.rsp - 208)
    (src : child.regs.rdi = s.regs.rdi) (dst : child.regs.rdx = localBase s)
    (link : continuation child = s.rip + 221) : Discv5.ShellSockaddr.X86_64.Entry .macos g child := by
  have room := e.stackRoom
  have spNat : child.regs.rsp.toNat = s.regs.rsp.toNat - 208 := by
    rw [sp, BitVec.toNat_sub_of_le room]; rfl
  have out (a : Val) (inside : (Discv5.ShellSockaddr.X86_64.outputRegion child).Contains a) :=
    workInFrame ((childOutput e dst).2 a inside)
  have callerReturn : (text s.rip).Contains (continuation child) := by
    rw [link]
    exact offset_in e.codeValid (by change 221 < mainImage.length; decide +kernel)
  refine ⟨childCode e pc stable, live, ?_, ?_, (childOutput e dst).1, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, (e.codeGrant _ (.inl callerReturn)).2, (e.codeGrant _ (.inl callerReturn)).1, ?_⟩
  · rw [Discv5.ShellSockaddr.X86_64.code, pc]; exact e.sockaddrCodeValid
  · rw [childInput src]; exact e.regionsValid _ (by simp)
  · change child.regs.rsp.toNat + 8 ≤ 2^64
    have := s.regs.rsp.isLt
    omega
  · have := e.stackAligned; omega
  · apply (e.readGrant _ (.inl ?_)).2
    rw [sp]
    simpa using stack_span e (width := 208) (off := 8) (i := 0) (by decide) (by decide)
  · intro a code
    rw [Discv5.ShellSockaddr.X86_64.code, pc] at code
    exact e.codeGrant a (.inr (.inl code))
  · intro a read
    rw [childInput src] at read
    exact e.readGrant a (read.elim (fun h => .inr (.inr (.inr (.inl h)))) (fun h => .inl (childSlot sp h)))
  · intro a write
    exact e.writeGrant a (.inl (out a write))
  · intro a code write
    rw [Discv5.ShellSockaddr.X86_64.code, pc] at code
    exact e.codeApart a (.inr (.inl code)) (.inl (out a write))
  · intro a read write
    rw [childInput src] at read
    exact e.inputApart (input s) (by simp) _ read (.inl (out a write))
  · intro a read write
    change child.regs.rsp.toNat ≤ a.toNat ∧ a.toNat < child.regs.rsp.toNat + 8 at read
    change child.regs.rdx.toNat ≤ a.toNat ∧ _ at write
    rw [dst, localBase, BitVec.toNat_sub_of_le (show 200 ≤ s.regs.rsp.toNat by omega)] at write
    change s.regs.rsp.toNat - 200 ≤ a.toNat ∧ _ at write
    omega
  · intro inside
    rw [Discv5.ShellSockaddr.X86_64.code, pc] at inside
    exact sockaddr_outside_caller e callerReturn inside
  · have encoded := childEncoded e stable src
    cases ep with
    | ipv4 => exact .inl encoded.2.1
    | ipv6 => exact .inr encoded.2.1

theorem sockaddrTrace (e : Entry g ep s) {trace}
    (entry : Discv5.ShellSockaddr.X86_64.Entry .macos g child)
    (pc : child.rip = sockaddrBase s.rip) (sp : child.regs.rsp = s.regs.rsp - 208)
    (src : child.regs.rdi = s.regs.rdi) (dst : child.regs.rdx = localBase s)
    (run : Completed .macos child.rip (continuation child) child trace after) :
    TraceWithin s (trace.map .sockaddr) := by
  have grants := (X86_64.MacOS.discv5_shell_sockaddr.equal.memorySafety _ _ _ _ entry run).1
  intro obs member
  obtain ⟨raw, listed, rfl⟩ := List.mem_map.mp member
  obtain ⟨code, reads, writes⟩ := grants raw listed
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · intro i fit
    have inside := (code i fit).1
    rw [Discv5.ShellSockaddr.X86_64.code, pc] at inside
    exact .inr (.inl inside)
  · intro p n shape i fit
    have inside := (reads p n shape i fit).1
    rw [childInput src] at inside
    exact inside.elim (fun h => .inr (.inr (.inr (.inl h)))) (fun h => .inl (childSlot sp h))
  · intro p n shape i fit
    exact .inl (workInFrame ((childOutput e dst).2 _ (writes p n shape i fit).1))

end Discv5.ShellOpen.X86_64.MacOS
