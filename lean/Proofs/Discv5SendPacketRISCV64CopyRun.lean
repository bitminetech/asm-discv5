import Proofs.Discv5SendPacketRISCV64Copy
import Proofs.Discv5CopyRISCV64Presence

namespace Discv5.SendPacket.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RequestMessage.RISCV64 (contains_index regionSpan aligned_add)

set_option maxRecDepth 4096

private theorem resume_loan {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) {offset : Nat} (fits : offset + 1 ≤ 124) (even : offset % 2 = 0) :
    (callerCode base).Contains (base + BitVec.ofNat 64 offset) ∧ (base + BitVec.ofNat 64 offset).toNat % 2 = 0 := by
  have step := regionSpan entry.callerValid (offset := offset) (width := 1) fits 0 (by decide)
  refine ⟨?_, aligned_add ?_ even (by decide)⟩
  · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using step
  · have := entry.alignment
    omega

theorem endpoint_loans {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (fits : Fits p s) :
    CopyLoans p s base (targetRegion s) (destinationEndpoint p s) (endpointResume base) := by
  obtain ⟨valid, allowed⟩ := id_slice entry fits
  obtain ⟨reached, aligned⟩ := resume_loan entry (offset := 76) (by decide) (by decide)
  exact ⟨fun _ input => .inr (.inl input), allowed, entry.targetValid, valid, rfl,
    (by change 32 < 2^64; decide), reached, aligned⟩

theorem data_loans {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (fits : Fits p s) :
    CopyLoans p s base (recordLoan p s) (destinationData p s) (copyResume base) := by
  obtain ⟨valid, allowed⟩ := data_slice entry fits
  obtain ⟨reached, aligned⟩ := resume_loan entry (offset := 94) (by decide) (by decide)
  have small := entry.cacheLimit
  refine ⟨fun _ input => .inr (.inr (.inr input)), allowed, record_valid entry, valid, rfl, ?_, reached, aligned⟩
  change packetLength p s < 2^64
  omega

abbrev CheckedCopy := Equal Discv5.Copy.RISCV64.requirements

structure CopyResult (p : Placement) (s u v : Machine) (source output : Region) (resume : Address) : Prop where
  frame : Frame p s v
  pc : v.regs.get? .PC = some resume
  sp : v.regs.get? .x2 = some (stack s).base
  kept : Discv5.Copy.RISCV64.Kept u v
  bytes : Discv5.Copy.RISCV64.inputBytes (copyPlacement p) v output.size output.base =
    Discv5.Copy.RISCV64.inputBytes (copyPlacement p) u source.size source.base
  outside : ∀ a, ¬(∃ vaddr, output.Contains vaddr ∧ a = p.physical vaddr) →
    v.mem[a.toNat]? = u.mem[a.toNat]?

theorem invoke_copy {p : Placement} {s u : Machine} {actual : Nat} {base resume : Address} {source output : Region}
    (checked : CheckedCopy) (entry : Entry p actual s base) (fits : Fits p s)
    (ready : CopyReady p s u base source output resume) (loans : CopyLoans p s base source output resume) :
    ∃ v trace, Discv5.Copy.RISCV64.Call (copyPC base) u v trace ∧ trace.length = 7 * output.size + 2 ∧
      CopyResult p s u v source output resume := by
  have child := copy_entry entry fits ready loans
  obtain ⟨out, input, ra⟩ := copy_region_arguments ready loans
  obtain ⟨⟨v, trace, run, len⟩, _⟩ := checked.termination (copyPlacement p) (copyPC base) u child
  obtain ⟨kept, sp, pc⟩ := checked.abi (copyPlacement p) (copyPC base) u v trace child run
  have safe := checked.memorySafety (copyPlacement p) (copyPC base) u v trace child run
  have outside (addr : Address) (away : ¬(∃ a, output.Contains a ∧ addr = p.physical a)) :
      v.mem[addr.toNat]? = u.mem[addr.toNat]? := by
    apply safe.2.2.2.1
    rintro ⟨i, fit, inside⟩
    have iFits : i < output.size := out ▸ fit
    have h : Discv5.Copy.RISCV64.pointer u = output.base := congrArg Region.base out
    have belongs := regionSpan loans.destinationValid (offset := i) (width := 1) (by omega) 0 (by decide)
    apply away
    refine ⟨output.base + BitVec.ofNat 64 i, ?_, ?_⟩
    · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using belongs
    · apply BitVec.eq_of_toNat_eq
      change addr.toNat = (p.physical (Discv5.Copy.RISCV64.pointer u + BitVec.ofNat 64 i)).toNat at inside
      rwa [h] at inside
  have frame : Frame p s v := by
    refine ⟨⟨ready.frame.stable.1.trans (copy_kept kept), ready.frame.stable.2.trans safe.2.2.2.2⟩, ?_,
      ready.frame.present.trans (fun r _ => Discv5.RISCV64.RegistersPresent.copy child run r)⟩
    intro addr outsideAll
    apply Eq.trans (outside addr _) (ready.frame.outside addr outsideAll)
    rintro ⟨a, hit, eq⟩
    exact outsideAll ⟨a, .inr (action_in_buffer entry fits (.inl (loans.destinationWrite a hit))), eq⟩
  have bytes := (checked.reference (copyPlacement p) (copyPC base) u v trace child run).1
  unfold Discv5.Copy.RISCV64.disclosed Discv5.Copy.reference at bytes
  change Discv5.Copy.RISCV64.inputBytes (copyPlacement p) v (Discv5.Copy.RISCV64.output u).size
    (Discv5.Copy.RISCV64.output u).base =
      Discv5.Copy.RISCV64.inputBytes (copyPlacement p) u (Discv5.Copy.RISCV64.input u).size
        (Discv5.Copy.RISCV64.input u).base at bytes
  rw [out, input] at bytes
  rw [out] at len
  exact ⟨v, trace, run, len, ⟨frame, pc.trans (congrArg some ra), sp.trans ready.sp, kept, bytes, outside⟩⟩

theorem CopyResult.stack {p : Placement} {s u v : Machine} {actual : Nat} {base resume : Address}
    {source output : Region} (entry : Entry p actual s base) (fits : Fits p s)
    (loans : CopyLoans p s base source output resume) (done : CopyResult p s u v source output resume)
    (saved : stackCells p s u) : stackCells p s v := by
  intro a own
  have outside : ¬(∃ b, output.Contains b ∧ p.physical a = p.physical b) := by
    rintro ⟨b, hit, eq⟩
    exact stack_buffer_disjoint entry own (action_in_buffer entry fits (.inl (loans.destinationWrite b hit))) eq
  exact (done.outside (p.physical a) outside).trans (saved a own)

end Discv5.SendPacket.RISCV64
