import ImportedProofs.Discv5ENRDecode.ARM64DecoderView

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace DecoderLayout

noncomputable def view (d : DecoderLayout) (s : State) : State :=
  s.setMem (d.plan.project s.mem)

/-- The entry predicates describe just the ABI, borrowed storage, byte layout,
    image contents, relocations and permissions. They make no execution claim. -/
structure Mapped (d : DecoderLayout) (off : Nat) (wire : ByteArray) (s : State) : Prop where
  entry : EntryBuffers d.base d.target d.encoded d.scratch d.out d.stack off wire (d.view s)
  buffers : 10240 ≤ d.scratch.bytes → ParserDataMap d.scratch d.out (d.view s).mem
  parser : ParserCallImages d.base d.target d.scratch d.out d.stack (d.view s).mem
  images : AuthenticationImages d.base d.target d.sha d.keccak d.calls d.scratch d.out d.stack (d.view s)
  outside : ¬ d.scope.protected (s.readReg64 .lr)

variable {d : DecoderLayout} {off : Nat} {wire : ByteArray} {s : State}

theorem Mapped.schedule (mapped : d.Mapped off wire s)
    (bindings : ParserCalls d.base d.target) (auth : AuthenticationCalls d.base d.target)
    (fpcr : BitVec 32) :
    ∃ trace, ∀ start : State, CPUProjection s = CPUProjection start →
      (∀ p, d.plan.visible p → s.mem.read8 p = start.mem.read8 p) →
      d.plan.Grants start.mem →
      ∀ (env : BorrowEnvironment d.scope (fun _ => True)) tick, ∃ last,
        ScheduledResult d.base d.target d.scratch d.out wire env tick start trace last ∧
        (d.scratch.bytes < 10240 → ∀ a, d.scratch.Contains a ∨ d.out.Contains a →
          last.mem.cells a = start.mem.cells a) := by
  have loaded := mapped.entry.platformImage mapped.parser mapped.images bindings auth (d.extent s.mem)
  obtain ⟨trace, run⟩ := mapped.entry.scheduled mapped.buffers mapped.parser mapped.images
    bindings auth fpcr loaded (d.plan.permissions s.mem)
    (fun a h => d.buffers a (.inr h)) mapped.outside
  refine ⟨trace, ?_⟩
  intro start cpu same grants env tick
  have loan : MemoryLoan d.scope (d.view s).mem start.mem := by
    change MemoryLoan d.scope (d.plan.project s.mem) start.mem
    rw [d.plan.independent s.mem same]
    exact d.plan.loan start.mem grants
  obtain ⟨last, result⟩ := run start cpu loan env tick
  exact ⟨last, result, fun small a hit =>
    result.frame a (d.buffers a hit) (d.shortFrame small mapped.entry.layout a hit)⟩

end DecoderLayout

end Discv5.ENRDecode.ARM64
