import Proofs.Discv5ShellOpenX86_64WindowsConfigure

namespace Discv5.ShellOpen.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.Windows

open Discv5.Bucket.X86_64 (offset_in read_word_unchanged)
open Discv5.ShellSockaddr.X86_64 (Completed)

set_option maxRecDepth 4096

theorem sockaddr_outside_caller {g ep s a}
    (e : Entry g ep s) (inCaller : (text s.rip).Contains a) :
    ¬ (sockaddrText s.rip).Contains a := by
  intro wrongly
  change s.rip.toNat ≤ a.toNat ∧ _ at inCaller
  change (s.rip - 416#64).toNat ≤ a.toNat ∧
    a.toNat < (s.rip - 416#64).toNat + (Discv5.ShellSockaddr.X86_64.Profile.windows.image).length at wrongly
  rw [BitVec.toNat_sub_of_le (show 416 ≤ s.rip.toNat by have := e.codeRoom; omega)] at wrongly
  have bound : (Discv5.ShellSockaddr.X86_64.Profile.windows.image).length ≤ 416 := by decide
  change s.rip.toNat - 416 ≤ a.toNat ∧
    a.toNat < s.rip.toNat - 416 + (Discv5.ShellSockaddr.X86_64.Profile.windows.image).length at wrongly
  have := e.codeRoom
  omega

variable {g : Grants} {ep : UDPEndpoint} {s child after : Cpu}

theorem childCode (e : Entry g ep s) (childPC : child.rip = sockaddrBase s.rip) (stable : Frame s child) :
    Discv5.ShellSockaddr.X86_64.ImageLoaded .windows child.rip child.mem := by
  unfold Discv5.ShellSockaddr.X86_64.ImageLoaded Discv5.ShellSockaddr.X86_64.memoryImage
  rw [childPC]
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range]
  · intro i hi fit
    simp only [List.getElem_map, List.getElem_range]
    rw [stable, e.sockaddrLoaded i fit, getElem!_pos _ i fit]
    exact e.codeApart _ (.inr (.inl (offset_in e.sockaddrCodeValid fit)))

theorem childEncoded (e : Entry g ep s) (stable : Frame s child) (src : child.regs.rdi = s.regs.rdi) :
    Discv5.ShellSockaddr.X86_64.Encoded child ep := by
  have read (i : Nat) (hi : i < 32) :
      child.mem.read (s.regs.rdi + BitVec.ofNat 64 i) = s.mem.read (s.regs.rdi + BitVec.ofNat 64 i) :=
    stable _ (e.inputApart (input s) (by simp) _ (offset_in (e.regionsValid (input s) (by simp)) hi))
  have tag : Discv5.ShellSockaddr.X86_64.tag child = Discv5.ShellSockaddr.X86_64.tag s := by
    unfold Discv5.ShellSockaddr.X86_64.tag Discv5.ShellSockaddr.X86_64.input
    rw [src]
    apply read_word_unchanged
    intro i hi
    have eq := read (8+i) (by omega)
    rw [BitVec.ofNat_add] at eq
    rw [BitVec.add_assoc]
    exact eq
  have port := read_word_unchanged s.regs.rdi (fun i hi => read i (by omega))
  have orig := e.encoded
  cases ep with
  | ipv4 addr p =>
    refine ⟨orig.1, tag.trans orig.2.1, ?_, ?_, ?_⟩
    · rw [Discv5.ShellSockaddr.X86_64.input, src, port]; exact orig.2.2.1
    · intro i
      rw [Discv5.ShellSockaddr.X86_64.input, src, read _ (by have := i.isLt; omega)]
      exact orig.2.2.2.1 i
    · intro i hi
      rw [Discv5.ShellSockaddr.X86_64.input, src, read _ (by omega)]
      exact orig.2.2.2.2 i hi
  | ipv6 addr p =>
    refine ⟨orig.1, tag.trans orig.2.1, ?_, ?_⟩
    · rw [Discv5.ShellSockaddr.X86_64.input, src, port]; exact orig.2.2.1
    · intro i
      rw [Discv5.ShellSockaddr.X86_64.input, src, read _ (by have := i.isLt; omega)]
      exact orig.2.2.2 i

theorem scratchAddress : localBase s + 48#64 = s.regs.rsp - 600#64 := by
  rw [localBase, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]; rfl

theorem childOutput (e : Entry g ep s) (dst : child.regs.rdx = localBase s + 48#64) :
    (Discv5.ShellSockaddr.X86_64.outputRegion child).Valid ∧
    ∀ a, (Discv5.ShellSockaddr.X86_64.outputRegion child).Contains a → (workArea s).Contains a := by
  have room := e.stackRoom
  have base : child.regs.rdx.toNat = s.regs.rsp.toNat - 600 := by
    rw [dst, scratchAddress, BitVec.toNat_sub_of_le (show 600 ≤ s.regs.rsp.toNat by omega)]; rfl
  have high := s.regs.rsp.isLt
  constructor
  · change child.regs.rdx.toNat + 32 ≤ 2^64; omega
  · intro a inside
    change child.regs.rdx.toNat ≤ a.toNat ∧ a.toNat < child.regs.rdx.toNat + 32 at inside
    change (s.regs.rsp - 656#64).toNat ≤ _ ∧ a.toNat < (s.regs.rsp - 656#64).toNat + 608
    rw [BitVec.toNat_sub_of_le room]
    change s.regs.rsp.toNat - 656 ≤ _ ∧ a.toNat < s.regs.rsp.toNat - 656 + 608
    omega

theorem childSlot {s child : Cpu} (sp : child.regs.rsp = s.regs.rsp - 656)
    {a : Val} (hit : (Discv5.ShellSockaddr.X86_64.returnSlot child).Contains a) :
    (frame s.regs.rsp).Contains a := by
  change child.regs.rsp.toNat ≤ a.toNat ∧ a.toNat < child.regs.rsp.toNat + 8 at hit
  rw [sp] at hit
  exact ⟨hit.1, Nat.lt_of_lt_of_le hit.2 (Nat.add_le_add_left (by decide : 8 ≤ 656) _)⟩

end Discv5.ShellOpen.X86_64.Windows
