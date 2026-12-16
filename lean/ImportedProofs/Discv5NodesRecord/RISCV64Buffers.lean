import ImportedProofs.Discv5NodesRecord.DecoderLayout
import Proofs.Discv5NodesRecordRISCV64Prelude
import Requirements.Discv5ENRDecodeRISCV64

namespace Discv5.NodesRecord.RISCV64

open Discv5.OnAddNode (RecordAt extent apart opposite word_at window_base Target observeBytes observe_succ word64)
open Discv5.OnAddNode.RISCV64 (load64 atBase)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Crypto.RISCV64 (CPU)
open Crypto.Reference (ByteList)
open Discv5.Reseed.RISCV64 (VirtualState TranslatedMemory)
open Discv5.ENRDecode.RISCV64 (Buffers inputBuffer scratchBuffer outputBuffer stackBuffer capacity)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

def recordList {l : Layout} (desc : Descriptor l) : ByteList := ⟨328,24,desc.wire⟩

variable {l : Layout} {desc : Descriptor l} {p : Placement} {s u : Machine} {base : Address}
  {layout : TranslatedMemory} {cpu : CPU}

private theorem logical_word (m : Arm64.Memory) (a : Address) (off : Nat) :
    m.read64 (a + BitVec.ofNat 64 off) =
      word64 (fun i => m.read8 (a + BitVec.ofNat 64 i)) off := by
  simp only [word64,BitVec.ofNat_add,← BitVec.add_assoc]
  rfl

theorem decoder_buffers (site : DecodeSite desc p base s u) (v : l.Valid) (target : l.target = .riscv64)
    (small : desc.wire.size ≤ 300) (virtual : VirtualState layout u cpu)
    (back : ∀ a, l.record.Contains a ∨ l.decoder.Contains a →
      layout.observed a ∧ layout.backing a = p.physical a)
    (read : ∀ a, l.record.Contains a ∨ l.decoder.Contains a ∨ l.output.Contains a ∨
      l.childStack.Contains a → cpu.mem.canRead a 1 = true)
    (write : ∀ a, l.decoder.Contains a ∨ l.output.Contains a ∨ l.childStack.Contains a →
      cpu.mem.canWrite a 1 = true) (even : (sitePC base 60).toNat % 2 = 0) :
    Buffers cpu (recordList desc) 10240 := by
  have regs := virtual.regs
  have ptr : cpu.reg 10 = l.record.base := by
    have r : (u.regs.get? .x10).map id = some (cpu.reg 10) := regs.gprs 10
    rw [Option.map_id,site.input] at r
    exact Option.some.inj r.symm
  have tmp : cpu.reg 11 = l.decoder.base := by
    have r : (u.regs.get? .x11).map id = some (cpu.reg 11) := regs.gprs 11
    rw [Option.map_id,site.scratch] at r
    exact Option.some.inj r.symm
  have out : cpu.reg 12 = l.output.base := by
    have r : (u.regs.get? .x12).map id = some (cpu.reg 12) := regs.gprs 12
    rw [Option.map_id,site.output] at r
    exact Option.some.inj r.symm
  have sp : cpu.reg 2 = l.childSP := by
    have r : (u.regs.get? .x2).map id = some (cpu.reg 2) := regs.gprs 2
    rw [Option.map_id,site.sp] at r
    exact Option.some.inj r.symm
  have ret : cpu.reg 1 = sitePC base 60 := by
    have r : (u.regs.get? .x1).map id = some (cpu.reg 1) := regs.gprs 1
    rw [Option.map_id,site.ret] at r
    exact Option.some.inj r.symm
  have same (a : Address) (hit : l.record.Contains a ∨ l.decoder.Contains a) :
      cpu.mem.read8 a = (view p u).byteAt a := by
    obtain ⟨observed,eq⟩ := back a hit
    rw [← virtual.ram a observed,eq]
    rfl
  have raw : RecordAt (recordView l cpu.mem.read8) desc.wire :=
    record_preserved site.bytes v small (fun a hit => same a (.inl hit))
  have input : inputBuffer cpu (recordList desc) = extent l.record := by rw [inputBuffer,ptr]; rfl
  have scratch : scratchBuffer cpu 10240 = extent l.decoder := by rw [scratchBuffer,tmp]; rfl
  have output : outputBuffer cpu = extent l.output := by rw [outputBuffer,out]; rfl
  have stackEq : stackBuffer cpu = extent l.childStack := by
    rw [stackBuffer,sp,Layout.childStack,target]; rfl
  have regions := decoder_regions v
  have room := regions.room
  have align := Layout.child_alignment v
  rw [target] at room align
  have cap : capacity cpu = BitVec.ofNat 64 10240 := by
    rw [capacity,tmp]
    apply Eq.trans _ site.capacity
    have eq (i : Nat) (hi : i < 8) :=
      same _ (Or.inr (Layout.decoder_header v hi))
    have logical := logical_word cpu.mem l.decoder.base 0
    have mapped := load64 (view p u) l.decoder.base 0
    simp only [BitVec.add_zero] at logical mapped
    rw [logical,mapped]
    unfold word64 atBase
    simp only [Nat.zero_add]
    rw [eq 0 (by decide),eq 1 (by decide),eq 2 (by decide),eq 3 (by decide),
      eq 4 (by decide),eq 5 (by decide),eq 6 (by decide),eq 7 (by decide)]
  refine ⟨⟨by change 24 ≤ 24; decide,by change 24%8 = 0; decide,by change 24 ≤ 328; decide,?_⟩,?_,?_,?_,by decide,cap,by decide,?_,?_,?_,?_,?_,?_,
    ?_,?_,?_,?_,?_,?_⟩
  · change desc.wire.size ≤ 328 - 24; omega
  · rw [input]; exact ⟨regions.record,fun a hit => read a (.inl hit)⟩
  · rw [ptr]
    refine ⟨?_,(logical_word cpu.mem l.record.base 8).trans raw.offset,
      (logical_word cpu.mem l.record.base 16).trans raw.count,?_⟩
    · have word := (logical_word cpu.mem l.record.base 0).trans raw.capacity
      simpa using word
    · intro i
      rw [getElem!_pos (recordList desc).bytes i.val i.isLt,ByteArray.getElem_eq_getElem_data]
      have value := raw.payload.atArray i.isLt
      rw [getElem!_pos desc.wire.data i.val i.isLt] at value
      exact value
  · rw [scratch]
    exact ⟨⟨regions.scratch,fun a hit => read a (.inr (.inl hit))⟩,fun a hit => write a (.inl hit)⟩
  · rw [output]
    exact ⟨⟨regions.output,fun a hit => read a (.inr (.inr (.inl hit)))⟩,fun a hit => write a (.inr (.inl hit))⟩
  · rw [stackEq]
    exact ⟨⟨regions.stack,fun a hit => read a (.inr (.inr (.inr hit)))⟩,fun a hit => write a (.inr (.inr hit))⟩
  · rw [sp]; exact room
  · rw [sp]; exact align
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · rw [ptr]; exact (Layout.aligned v).2.2.1
    · rw [tmp]; exact (Layout.aligned v).2.2.2.2.1
    · rw [out]; exact (Layout.aligned v).1
  · rw [ret]; exact even
  · rw [input,scratch]; exact regions.recordScratch
  · rw [input,output]; exact regions.recordOutput
  · rw [input,stackEq]; exact regions.recordStack
  · rw [scratch,output]; exact regions.scratchOutput
  · rw [scratch,stackEq]; exact regions.scratchStack
  · rw [output,stackEq]; exact regions.outputStack

end Discv5.NodesRecord.RISCV64
