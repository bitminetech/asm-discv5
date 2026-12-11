import ImportedProofs.Discv5RandomARM64.ChildResult
import ImportedProofs.Discv5RandomARM64.ChildTrace
import Equal.Discv5CopyARM64

namespace Discv5.Random.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Discv5.Reseed.ARM64 (Word linkState)
open Discv5.ARM64.SHA256 (LinkedCall)
open Discv5.Copy.ARM64 (Within)

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

def remaining (s : State) : Nat := (s.readReg64 .x21).toNat
def output (s : State) : Region := ⟨s.readReg64 .x20, remaining s⟩
def wrapperImage (base : Word) : Region := ⟨base,184⟩
def copyImage (base : Word) : Region := ⟨base,48⟩

theorem region_of_within (span : Region) (valid : span.Valid) {p : Word}
    (inside : Within span.base span.bytes p) : span.Contains p := by
  obtain ⟨i, bound, rfl⟩ := inside
  exact caller_region_contains_offset span valid i bound

structure CopyRegisters (s t : State) : Prop where
  length : Discv5.Copy.ARM64.size t = min (remaining s) 32
  destination : t.readReg64 .x0 = s.readReg64 .x20
  source : t.readReg64 .x1 = s.sp + 64#64
  root : t.readReg64 .x19 = s.readReg64 .x19
  reduced : t.readReg64 .x21 = s.readReg64 .x21 - chunk (s.readReg64 .x21)
  keepDestination : t.readReg64 .x20 = s.readReg64 .x20
  mem : t.mem = s.mem
  stack : t.sp = s.sp
  status : t.status = s.status

theorem copy_input_registers (s : State) (target : Word) : CopyRegisters s (copyInput s target) := by
  have len : (copyInput s target).readReg64 .x2 = chunk (s.readReg64 .x21) := by
    simp (config := {decide := true}) [copyInput, linkState, copyArgs, selected, compared,
      Reg.x2, Reg.x0, Reg.x1, Reg.x21, Reg.x30]
  refine ⟨?_, ?_, rfl, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · unfold Discv5.Copy.ARM64.size remaining
    rw [len,chunk_nat]
  · simp (config := {decide := true}) [copyInput, linkState, copyArgs, selected, compared,
      Reg.x2, Reg.x0, Reg.x1, Reg.x20, Reg.x30]
  · simp (config := {decide := true}) [copyInput, linkState, copyArgs, selected, compared,
      Reg.x2, Reg.x0, Reg.x1, Reg.x19, Reg.x21, Reg.x30]
  · simp (config := {decide := true}) [copyInput, linkState, copyArgs, selected, compared,
      Reg.x2, Reg.x0, Reg.x1, Reg.x21, Reg.x30]
  · simp (config := {decide := true}) [copyInput, linkState, copyArgs, selected, compared,
      Reg.x2, Reg.x0, Reg.x1, Reg.x20, Reg.x21, Reg.x30]

theorem copy_continuation {base copy : Word} {s : State} (pc : s.pc = base + 116#64) :
    (copyInput s copy).readReg64 .lr = base + 144#64 := by
  change (((s.pc + 4#64) + 4#64) + 4#64) + 12#64 + 4#64 = _
  rw [pc]
  simp only [BitVec.add_assoc]
  rfl

theorem clamp_reduces (s : State) (target : Word) :
    remaining (copyInput s target) = remaining s - min (remaining s) 32 := by
  unfold remaining
  rw [(copy_input_registers s target).reduced, BitVec.toNat_sub_of_le]
  · rw [chunk_nat]
  · change (chunk (s.readReg64 .x21)).toNat ≤ (s.readReg64 .x21).toNat
    rw [chunk_nat]
    exact Nat.min_le_left ..

structure CopyAuthority (base target : Word) (s : State) : Prop where
  aligned : s.sp.toNat % 16 = 0
  returnAligned : (base + 144#64).toNat % 4 = 0
  returnSeparate : ¬ Within target 48 (base + 144#64)
  sourceValid : (digest s).Valid
  sourceRead : ∀ p, (digest s).Contains p → s.mem.canRead p 1 = true
  outputValid : (output s).Valid
  outputWrite : ∀ p, (output s).Contains p → s.mem.canWrite p 1 = true
  outputSource : (output s).Disjoint (digest s)
  outputCode : (output s).Disjoint (copyImage target)
  copyValid : (copyImage target).Valid
  copyLoaded : Discv5.Copy.ARM64.ImageLoaded target s.mem

theorem copy_entry {base target : Word} {calls : BranchWords} {s : State}
    (pc : s.pc = base + 116#64) (live : s.status = .Running)
    (loaded : (program base calls).CodeLoaded s.mem) (a : CopyAuthority base target s) :
    Discv5.Copy.ARM64.Entry (copyInput s target) := by
  let t := copyInput s target
  have regs := copy_input_registers s target
  have len : Discv5.Copy.ARM64.size t = min (remaining s) 32 := regs.length
  have dst : t.readReg64 .x0 = s.readReg64 .x20 := regs.destination
  have src : t.readReg64 .x1 = (digest s).base := regs.source
  have mem : t.mem = s.mem := regs.mem
  have sp : t.sp = s.sp := regs.stack
  have ret : Discv5.Copy.ARM64.continuation t = base + 144#64 := copy_continuation pc
  have code : t.pc = target := rfl
  have c0 : min (remaining s) 32 ≤ (output s).bytes := Nat.min_le_left ..
  have c1 : min (remaining s) 32 ≤ (digest s).bytes := Nat.min_le_right ..
  have outFit : (⟨Discv5.Copy.ARM64.destination t, Discv5.Copy.ARM64.size t⟩ : Region).Valid := by
    change (t.readReg64 .x0).toNat + Discv5.Copy.ARM64.size t ≤ 2^64
    rw [dst,len]
    have h := a.outputValid
    change (s.readReg64 .x20).toNat + remaining s ≤ 2^64 at h
    exact Nat.le_trans (Nat.add_le_add_left c0 _) h
  have inFit : (⟨Discv5.Copy.ARM64.source t, Discv5.Copy.ARM64.size t⟩ : Region).Valid := by
    change (t.readReg64 .x1).toNat + Discv5.Copy.ARM64.size t ≤ 2^64
    rw [src,len]
    exact Nat.le_trans (Nat.add_le_add_left c1 _) a.sourceValid
  have outWithin (p : Word) (h : Within (t.readReg64 .x0) (Discv5.Copy.ARM64.size t) p) :
      (output s).Contains p := by
    rw [dst,len] at h
    obtain ⟨i,hi,rfl⟩ := h
    exact caller_region_contains_offset (output s) a.outputValid i (Nat.lt_of_lt_of_le hi c0)
  have sourceWithin (p : Word) (h : Within (t.readReg64 .x1) (Discv5.Copy.ARM64.size t) p) :
      (digest s).Contains p := by
    rw [src,len] at h
    obtain ⟨i,hi,rfl⟩ := h
    exact caller_region_contains_offset (digest s) a.sourceValid i (Nat.lt_of_lt_of_le hi c1)
  refine ⟨⟨⟨?_, regs.status.trans live, ?_⟩, rfl, ?_, ?_, ?_, ?_⟩,
    ?_, inFit, outFit, ?_, ?_, ?_⟩
  · rw [code,mem]
    exact a.copyLoaded
  · rw [code,ret]
    exact a.returnSeparate
  · rw [mem,dst,len]
    simpa only [show (output s).base = s.readReg64 .x20 from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      using caller_region_write s.mem (output s) a.outputValid a.outputWrite 0 _
        (by simpa only [Nat.zero_add] using c0)
  · rw [mem,src,len]
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      caller_region_read s.mem (digest s) a.sourceValid a.sourceRead 0 _
        (by simpa only [Nat.zero_add] using c1)
  · intro p hc ho
    rw [code] at hc
    exact a.outputCode p ⟨outWithin p ho, region_of_within (copyImage target) a.copyValid hc⟩
  · exact fun p src out => a.outputSource p ⟨outWithin p out, sourceWithin p src⟩
  · rw [code]
    exact a.copyValid
  · rw [sp]
    exact a.aligned
  · rw [ret]
    exact a.returnAligned
  · have picked : (program base calls).fetch (base + 144#64) =
        some (.logicalShift .W64 .ORR .x20 .xzr .x0 .LSL 0) :=
      (word_fetch base calls ⟨36,by decide⟩).trans (show decode 0xaa0003f4#32 = _ from by decide +kernel)
    rw [ret,mem]
    exact fetchMem_some_canExec _ _ _ _ (loaded_fetch_of_fetch loaded picked)

end Discv5.Random.ARM64
