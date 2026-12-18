import Proofs.Discv5ShellOpenX86_64WindowsConfigure

namespace Discv5.ShellOpen.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.Windows

open Discv5.Bucket.X86_64 (offset_in)
open Discv5.ShellEndpoint.X86_64 (Completed)

set_option maxRecDepth 4096

theorem shifted_output {s : Cpu} (whole : (eventRegion s).Valid) :
    let r : Region := ⟨s.regs.rdx + 24, 32⟩
    r.Valid ∧ ∀ p, r.Contains p → (eventRegion s).Contains p := by
  change (s.regs.rdx + 24#64).toNat + 32 ≤ 2^64 ∧
    ∀ p : Val, (s.regs.rdx + 24#64).toNat ≤ p.toNat ∧ p.toNat < (s.regs.rdx + 24#64).toNat + 32 →
      s.regs.rdx.toNat ≤ p.toNat ∧ p.toNat < s.regs.rdx.toNat + 56
  change s.regs.rdx.toNat + 56 ≤ 2^64 at whole
  have start : (s.regs.rdx + 24#64).toNat = s.regs.rdx.toNat + 24 := by
    rw [BitVec.toNat_add]
    change (s.regs.rdx.toNat + 24) % 2^64 = _
    rw [Nat.mod_eq_of_lt (by omega)]
  rw [start]
  constructor
  · omega
  · intro a inside
    omega

private theorem endpoint_outside_caller {g ep s a}
    (e : Entry g ep s) (inCaller : (text s.rip).Contains a) :
    ¬ (endpointText s.rip).Contains a := by
  intro wrongly
  change s.rip.toNat ≤ a.toNat ∧ _ at inCaller
  change (s.rip - 272#64).toNat ≤ a.toNat ∧
    a.toNat < (s.rip - 272#64).toNat + (Discv5.ShellEndpoint.X86_64.image .windows).length at wrongly
  rw [BitVec.toNat_sub_of_le (show 272 ≤ s.rip.toNat by have := e.codeRoom; omega)] at wrongly
  have bound : (Discv5.ShellEndpoint.X86_64.image .windows).length ≤ 272 := by decide
  change s.rip.toNat - 272 ≤ a.toNat ∧
    a.toNat < s.rip.toNat - 272 + (Discv5.ShellEndpoint.X86_64.image .windows).length at wrongly
  have := e.codeRoom
  omega

theorem endpoint_entry {g ep s child}
    (e : Entry g ep s) (stable : Frame s child) (live : child.ms = none)
    (pc : child.rip = endpointBase s.rip)
    (sp : child.regs.rsp = s.regs.rsp - 656)
    (source : child.regs.rdi = s.regs.rsp - 600)
    (destination : child.regs.rsi = s.regs.rdx + 24)
    (link : Discv5.ShellEndpoint.X86_64.continuation child = s.rip + 412) :
    Discv5.ShellEndpoint.X86_64.Entry .windows g child := by
  have whole := e.regionsValid (eventRegion s) (by simp)
  obtain ⟨outputValid, outputIncluded⟩ := shifted_output whole
  have srcNat : child.regs.rdi.toNat = s.regs.rsp.toNat - 600 := by
    rw [source, BitVec.toNat_sub_of_le]
    · rfl
    · have := e.stackRoom
      change 600 ≤ s.regs.rsp.toNat
      omega
  have spNat : child.regs.rsp.toNat = s.regs.rsp.toNat - 656 := by
    rw [sp, BitVec.toNat_sub_of_le]
    · rfl
    · have := e.stackRoom
      change 656 ≤ s.regs.rsp.toNat
      omega
  have frameNat : (frame s.regs.rsp).base.toNat = s.regs.rsp.toNat - 656 :=
    BitVec.toNat_sub_of_le e.stackRoom
  have sourceIncluded (a : Val) (inside : (Discv5.ShellEndpoint.X86_64.inputRegion child).Contains a) :
      (frame s.regs.rsp).Contains a := by
    change child.regs.rdi.toNat ≤ a.toNat ∧ a.toNat < child.regs.rdi.toNat + 24 at inside
    change (frame s.regs.rsp).base.toNat ≤ a.toNat ∧ a.toNat < (frame s.regs.rsp).base.toNat + 656
    rw [srcNat] at inside
    rw [frameNat]
    have := e.stackRoom
    omega
  have slotIncluded (a : Val) (inside : (Discv5.ShellEndpoint.X86_64.returnSlot child).Contains a) :
      (frame s.regs.rsp).Contains a := by
    change child.regs.rsp.toNat ≤ a.toNat ∧ a.toNat < child.regs.rsp.toNat + 8 at inside
    change (frame s.regs.rsp).base.toNat ≤ a.toNat ∧ a.toNat < (frame s.regs.rsp).base.toNat + 656
    rw [spNat] at inside
    rw [frameNat]
    have := e.stackRoom
    omega
  have outIn (a : Val) (inside : (Discv5.ShellEndpoint.X86_64.outputRegion child).Contains a) :
      (eventRegion s).Contains a := by
    apply outputIncluded a
    change child.regs.rsi.toNat ≤ a.toNat ∧ a.toNat < child.regs.rsi.toNat + 32 at inside
    rw [destination] at inside
    exact inside
  have callerReturn : (text s.rip).Contains (Discv5.ShellEndpoint.X86_64.continuation child) := by
    rw [link]
    exact offset_in e.codeValid (by change 412 < body.length; decide)
  refine ⟨?_, live, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Discv5.ShellEndpoint.X86_64.ImageLoaded Discv5.ShellEndpoint.X86_64.memoryImage
    rw [pc]
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range]
    · intro i hi fit
      simp only [List.getElem_map, List.getElem_range]
      rw [stable, e.endpointLoaded i fit, getElem!_pos (Discv5.ShellEndpoint.X86_64.image .windows) i fit]
      exact e.codeApart _ (.inr (.inr (offset_in e.endpointCodeValid fit)))
  · rw [Discv5.ShellEndpoint.X86_64.code, pc]
    exact e.endpointCodeValid
  · change child.regs.rdi.toNat + 24 ≤ 2^64
    rw [srcNat]
    have := s.regs.rsp.isLt
    omega
  · change child.regs.rsi.toNat + 32 ≤ 2^64
    rw [destination]
    exact outputValid
  · change child.regs.rsp.toNat + 8 ≤ 2^64
    rw [spNat]
    have := s.regs.rsp.isLt
    omega
  · rw [spNat]
    have := e.stackRoom
    have := e.stackAligned
    omega
  · apply (e.readGrant _ (.inl ?_)).2
    rw [sp]
    simpa using stack_span e (width := 656) (off := 8) (i := 0) (by decide) (by decide)
  · intro a code
    rw [Discv5.ShellEndpoint.X86_64.code, pc] at code
    exact e.codeGrant a (.inr (.inr code))
  · intro a read
    exact e.readGrant a (.inl (read.elim (sourceIncluded a) (slotIncluded a)))
  · intro a write
    exact e.writeGrant a (.inr (.inr (outIn a write)))
  · intro a code write
    rw [Discv5.ShellEndpoint.X86_64.code, pc] at code
    exact e.codeApart a (.inr (.inr code)) (.inr (.inr (outIn a write)))
  · intro a read write
    exact e.outputApart a (sourceIncluded a read) (outIn a write)
  · intro a read write
    exact e.outputApart a (slotIncluded a read) (outIn a write)
  · intro inside
    rw [Discv5.ShellEndpoint.X86_64.code, pc] at inside
    exact endpoint_outside_caller e callerReturn inside
  · exact (e.codeGrant _ (.inl callerReturn)).2
  · exact (e.codeGrant _ (.inl callerReturn)).1

theorem checked_endpoint_trace {g ep s child after trace}
    (e : Entry g ep s)
    (entry : Discv5.ShellEndpoint.X86_64.Entry .windows g child)
    (pc : child.rip = endpointBase s.rip) (stack : child.regs.rsp = s.regs.rsp - 656)
    (input : child.regs.rdi = s.regs.rsp - 600) (output : child.regs.rsi = s.regs.rdx + 24)
    (run : Completed .windows child.rip (Discv5.ShellEndpoint.X86_64.continuation child) child trace after) :
    TraceWithin s (trace.map .endpoint) := by
  have grants := (X86_64.Windows.discv5_shell_endpoint.equal.memorySafety _ _ _ _ entry run).1
  have frameBase : (frame s.regs.rsp).base.toNat = s.regs.rsp.toNat - 656 :=
    BitVec.toNat_sub_of_le e.stackRoom
  have enough := e.stackRoom
  have source (a : Val) (inside : (Discv5.ShellEndpoint.X86_64.inputRegion child).Contains a) :
      (frame s.regs.rsp).Contains a := by
    change child.regs.rdi.toNat ≤ a.toNat ∧ a.toNat < child.regs.rdi.toNat + 24 at inside
    rw [input, BitVec.toNat_sub_of_le (show 600 ≤ s.regs.rsp.toNat by omega)] at inside
    change (frame s.regs.rsp).base.toNat ≤ a.toNat ∧ a.toNat < (frame s.regs.rsp).base.toNat + 656
    rw [frameBase]
    change s.regs.rsp.toNat - 600 ≤ a.toNat ∧ a.toNat < s.regs.rsp.toNat - 600 + 24 at inside
    omega
  have returnWord (a : Val) (inside : (Discv5.ShellEndpoint.X86_64.returnSlot child).Contains a) :
      (frame s.regs.rsp).Contains a := by
    change child.regs.rsp.toNat ≤ a.toNat ∧ a.toNat < child.regs.rsp.toNat + 8 at inside
    rw [stack, BitVec.toNat_sub_of_le (show 656 ≤ s.regs.rsp.toNat by omega)] at inside
    change (frame s.regs.rsp).base.toNat ≤ a.toNat ∧ a.toNat < (frame s.regs.rsp).base.toNat + 656
    rw [frameBase]
    change s.regs.rsp.toNat - 656 ≤ a.toNat ∧ a.toNat < s.regs.rsp.toNat - 656 + 8 at inside
    omega
  intro obs member
  obtain ⟨raw, listed, rfl⟩ := List.mem_map.mp member
  obtain ⟨code, reads, writes⟩ := grants raw listed
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · intro i fit
    right; right
    have inside := (code i fit).1
    rw [Discv5.ShellEndpoint.X86_64.code, pc] at inside
    exact inside
  · intro p n shape i fit
    left
    exact ((reads p n shape i fit).1).elim (source _) (returnWord _)
  · intro p n shape i fit
    right; right
    have inside := (writes p n shape i fit).1
    change (⟨child.regs.rsi, 32⟩ : Region).Contains _ at inside
    rw [output] at inside
    exact (shifted_output (e.regionsValid (eventRegion s) (by simp))).2 _ inside

end Discv5.ShellOpen.X86_64.Windows
