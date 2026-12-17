import ImportedProofs.Discv5NodesRecord.ARM64Staging
import ImportedProofs.Discv5NodesRecord.ARM64DecoderRegs

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
open Arm64 Crypto.ARM64.Imported
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.ENRDecode.ARM64 (Invocation ScheduledResult instructionCeiling)
open Discv5.Hash.ARM64 (stationary)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.ARM64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)

variable {l : Layout} {d : Descriptor l} {s : State} {images : Binding} {t : State}
    {e : FrontLoad d s images} {f : FrontLoad d t images}
    {ba bb : List Copy.ARM64.Observation} {ea eb : List InstructionObservation} {u w : State}

theorem copy_trace
    (a : Front e ba ea u) (b : Front f bb eb w) (pc : s.pc = t.pc) : ba = bb := by
  have left := a.copySite
  have right := b.copySite
  have same : Copy.ARM64.PublicEq a.a b.a := by
    exact ⟨by rw [left.pc,right.pc,pc],left.dst.trans right.dst.symm,left.src.trans right.src.symm,
      congrArg BitVec.toNat (left.len.trans right.len.symm),left.sp.trans right.sp.symm,
      by unfold Copy.ARM64.continuation; rw [left.ret,right.ret,pc]⟩
  have trace := ARM64.discv5_copy.equal.publicTrace
  simp only [Copy.ARM64.requirements] at trace
  exact (trace _ _ _ _ _ _ a.copyEntry b.copyEntry same a.copied b.copied).1

open Discv5.OnAddNode (observeBytes observe_succ)
open Discv5.ENRDecode.ARM64 (DecoderLayout)
open Discv5.Bucket.ARM64 (write64_bytes stack)
open Discv5.Zero.ARM64 (Within)

private theorem agree_visible (a : Front e ba ea u) (b : Front f bb eb w)
    (visibleAtEntry : ∀ p, (deployment l s images).immutable p → ¬l.stack.Contains p ∧
      s.mem.read8 p = t.mem.read8 p) :
    ∀ p, (deployment l s images).plan.visible p → a.decoder.cpu.mem.read8 p = b.decoder.cpu.mem.read8 p := by
  intro p visible
  rw [a.cpuAt,b.cpuAt,a.activation,b.activation]
  change (a.b.mem.write64 l.decoder.base 10240).read8 p = (b.b.mem.write64 l.decoder.base 10240).read8 p
  apply write_word
  rcases visible with imm | ⟨hit,upper⟩
  · left
    obtain ⟨outside,same⟩ := visibleAtEntry p imm
    have save (x : State) (h : HeaderEntry l x) : (spilled x).read8 p = x.mem.read8 p := by
      unfold Memory.read8
      rw [spilled_cells h.save]
      rw [saved_region h]
      exact fun inside => outside ((Layout.stack_partition e.valid).1.2 p inside)
    rw [a.payload,b.payload]
    apply write_bytes
    left
    unfold preparedMemory
    exact write_word _ _ (.inl (write_word _ _ (.inl (write_word _ _ (.inl
      ((save s e.header).trans (same.trans (save t f.header).symm)))))))
  · right
    have lo : l.decoder.base.toNat ≤ p.toNat := hit.1
    change p.toNat < l.decoder.base.toNat + 8 at upper
    refine ⟨p.toNat-l.decoder.base.toNat,by omega,?_⟩
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : p.toNat-l.decoder.base.toNat < 2^64),
      Nat.add_sub_of_le lo,Nat.mod_eq_of_lt p.isLt]

private theorem unique {d : DecoderLayout} (c : Invocation d) {x y : State}
    (one : c.Scheduled (stationary d.scope) 0 ea x) (two : c.Scheduled (stationary d.scope) 0 eb y) :
    ea = eb := by
  have terminate := ARM64.discv5_enr_decode.equal.termination
  simp only [ENRDecode.ARM64.requirements] at terminate
  obtain ⟨_,_,_,_,_,first⟩ := terminate d c (stationary d.scope) 0
  exact ((first _ _ one.1 one.2.2).2 one.2.1).1.trans ((first _ _ two.1 two.2.2).2 two.2.1).1.symm

private theorem pair {d d' : DecoderLayout} (a : Invocation d) (b : Invocation d') (place : d = d')
    (regs : CPUProjection a.cpu = CPUProjection b.cpu)
    (visible : ∀ p, d.plan.visible p → a.cpu.mem.read8 p = b.cpu.mem.read8 p)
    (first : a.Scheduled (stationary d.scope) 0 ea u)
    (second : b.Scheduled (stationary d'.scope) 0 eb w) : ea = eb := by
  subst d'
  have paired := ARM64.discv5_enr_decode.equal.publicTrace
  simp only [ENRDecode.ARM64.requirements] at paired
  obtain ⟨_,_,_,left,right⟩ := paired d a b (stationary d.scope) (stationary d.scope) 0 0 ⟨regs,visible⟩
  exact (unique a first left).trans (unique b right second)

theorem decoder_trace (a : Front e ba ea u) (b : Front f bb eb w)
    (regs : CPUProjection s = CPUProjection t)
    (visibleAtEntry : ∀ p, (deployment l s images).immutable p → ¬l.stack.Contains p ∧
      s.mem.read8 p = t.mem.read8 p) : ea = eb := by
  have pc : s.pc = t.pc := by have h := congrArg State.pc regs; exact h
  exact pair a.decoder b.decoder (by simp only [deployment,pc]) (decoder_regs a b regs)
    (agree_visible a b visibleAtEntry) a.ran b.ran

end Discv5.NodesRecord.ARM64
