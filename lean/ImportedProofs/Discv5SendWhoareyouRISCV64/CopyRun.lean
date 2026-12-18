import ImportedProofs.Discv5ReseedRISCV64.Eager
import ImportedProofs.Discv5SendWhoareyouRISCV64.CopyBridge

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.Baseline (Region)
open Discv5.Copy.RISCV64 (Placement codeRegion)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

structure CopyRun {layout : TranslatedMemory} {ordinary : Addr → Prop}
    (binary : Binary) (base : Addr) (segment : CopySegment) (original s : CPU)
    (child final : RegisterMachine) (out : CPU) (peers : List (Option (PeerWrite layout ordinary)))
    (events : List Discv5.Copy.RISCV64.Access) : Prop where
  path : ScheduledCopyPath layout ordinary (segment.callee.target binary base) child peers events final
  call : ∃ p : Placement, ∃ serial,
    Discv5.Copy.RISCV64.Entry p (segment.callee.target binary base) child ∧
    (∀ a, p.physical a = layout.backing a) ∧
    Discv5.Copy.RISCV64.input child = segment.source original ∧
    Discv5.Copy.RISCV64.output child = segment.target original ∧
    Discv5.Copy.RISCV64.Call (segment.callee.target binary base) child serial events ∧
    final = applyHistory peers.reverse serial
  shape : events = Discv5.Copy.RISCV64.publicTrace (segment.callee.target binary base)
    segment.bytes (segment.target original).base (segment.source original).base
  cost : events.length = 7 * segment.bytes + 2
  returned : out.pc = segment.callee.resume base
  view : VirtualState layout final out
  registers : SystemRegistersAgree child final
  frame : RAMFrame ordinary child final
  copied : ∀ i < segment.bytes,
    out.mem.read8 ((segment.target original).base + BitVec.ofNat 64 i) =
      s.mem.read8 ((segment.source original).base + BitVec.ofNat 64 i)
  preserved : ∀ a, layout.observed a → ¬(segment.target original).Contains a →
    out.mem.read8 a = s.mem.read8 a
  rights : SamePermission s out
  eager : KeepsEager s.mem out.mem
  cursor : out.reg 10 = (segment.target original).base + BitVec.ofNat 64 segment.bytes
  saved : ∀ r ∈ ([2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] : List Reg),
    out.reg r = s.reg r

set_option maxHeartbeats 2400000 in
theorem run_copy_segment {binary : Binary} {base : Addr} {segment : CopySegment}
    {original s : CPU} {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {before child : RegisterMachine} {p : Placement}
    (call : LinkedCall binary base segment.callee s layout before child)
    (arguments : CopyRegisters original s segment)
    (entry : Discv5.Copy.RISCV64.Entry p (segment.callee.target binary base) child)
    (scratchFit : (scratch original).Valid) (recordFit : (challengeSlot original).Valid)
    (apart : (challengeSlot original).Disjoint (scratch original))
    (observeScratch : ∀ a, (scratch original).Contains a → layout.observed a)
    (observeRecord : ∀ a, (challengeSlot original).Contains a → layout.observed a)
    (observeCode : ∀ a, (codeRegion (segment.callee.target binary base)).Contains a →
      layout.observed a)
    (mapping : ∀ a, p.physical a = layout.backing a)
    (ordinaryRAM : ∀ a, ordinary a → p.ordinary a)
    (ramOrdinary : ∀ a, p.ordinary a → ordinary a)
    (injective : ∀ a b, layout.observed a → (segment.target original).Contains b →
      layout.backing a = layout.backing b → a = b)
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = 7 * segment.bytes + 2) :
    ∃ final out events, CopyRun binary base segment original s child final out peers events := by
  have permits := segment_peer_authority call arguments scratchFit recordFit apart
    observeScratch observeRecord observeCode mapping ordinaryRAM
  obtain ⟨ended, events, called, returned, view, cost, frame, stable, copy, unchanged, _, cursor, kept,
    schedule⟩ := linked_copy_stage call entry mapping permits
  obtain ⟨source, target⟩ := copy_regions call arguments
  have targetSize : (segment.target original).size = segment.bytes := by cases segment <;> rfl
  have shape := actualCopyTrace entry called
  change events = Discv5.Copy.RISCV64.publicTrace _ (Discv5.Copy.RISCV64.output child).size
    (Discv5.Copy.RISCV64.output child).base (Discv5.Copy.RISCV64.input child).base at shape
  rw [target, source, targetSize] at shape
  rw [target, targetSize] at cost
  let history := peers.reverse
  let final := applyHistory history ended
  have frameFinal : RAMFrame ordinary child final :=
    (frame_widen frame ramOrdinary).trans (history_frame ended history)
  refine ⟨final, _, events, ⟨schedule peers (ticks.trans cost.symm),
    ⟨p, ended, entry, mapping, source, target, called, rfl⟩, shape, cost, returned,
    history_view view history, stable.trans (history_system ended history), frameFinal,
    segment_payload call arguments scratchFit recordFit apart observeScratch observeRecord copy,
    ?_, fun a => (projected_permissions_rwx layout ended s.mem a).symm, projection_eager layout ended s.mem,
    segment_cursor call arguments cursor, ?_⟩⟩
  · intro a observed outside
    have targetFit := (segment.geometry scratchFit recordFit apart).2.1
    exact unchanged a (segment_frame call arguments targetFit outside
      (fun b => injective a b observed) mapping)
  · intro r member
    have h := kept r (List.mem_cons_of_mem _ member)
    rcases h with same | impossible
    · exact same
    · subst r
      exact False.elim ((by decide : (1 : Reg) ∉ [2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]) member)

theorem CallerText.after_copy {binary : Binary} {base : Addr} {segment : CopySegment}
    {original initial source output : CPU} {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {entry final : RegisterMachine} {peers : List (Option (PeerWrite layout ordinary))}
    {events : List Discv5.Copy.RISCV64.Access}
    (code : CallerText binary base initial source)
    (run : CopyRun binary base segment original source entry final output peers events)
    (observed : ∀ i < Crypto.Keccak256.byteLength binary.chunks,
      layout.observed (base + BitVec.ofNat 64 i))
    (disjoint : ∀ i < Crypto.Keccak256.byteLength binary.chunks,
      ¬(segment.target original).Contains (base + BitVec.ofNat 64 i)) :
    CallerText binary base initial output :=
  code.after run.rights (fun i hi => run.preserved _ (observed i hi) (disjoint i hi))

end Discv5.SendWhoareyou.RISCV64
