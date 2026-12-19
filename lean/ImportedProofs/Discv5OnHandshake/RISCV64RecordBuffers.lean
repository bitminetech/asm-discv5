import ImportedProofs.Discv5OnHandshake.RecordBytes
import ImportedProofs.Discv5OnHandshake.RISCV64Back
import ImportedProofs.Discv5OnAddNode.RISCV64Invocation
import ImportedProofs.Discv5PacketEncode.RISCV64Platform

namespace Discv5.OnHandshake.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Crypto.RISCV64 (CPU)
open Crypto.Reference (ByteList)
open Discv5.Reseed.RISCV64 (VirtualState TranslatedMemory)
open Discv5.ENRDecode.RISCV64 (Buffers inputBuffer scratchBuffer outputBuffer stackBuffer capacity)

open SendMessage (Layout Within)
open OnMessagePacket (childArea callSP)
open PacketEncode.RISCV64 (fixedRegs ramView)
open OnAddNode.RISCV64 (load64 atBase)
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

variable {base : Word} {l : Layout} {msg : SendMessage.Input} {q : Pointers}
  {i : Input} {u : Machine} {p : Placement} {layout : TranslatedMemory} {cpu : CPU}

theorem record_args (site : AtChild base l q .decode u) (work : q.work = l.scratch.base) :
    u.regs.get? .x10 = some (embedded l).base ∧
    u.regs.get? .x11 = some (arena l).base ∧
    u.regs.get? .x12 = some (publication l).base := by
  have a := site.args.2
  simp only [Arguments,actual,Port.arguments,List.length_cons,List.length_nil,
    List.take_succ_cons,List.take_zero,List.map_cons,List.map_nil,List.cons.injEq,
    and_true,work] at a
  exact a

open OnAddNode (word64)

def recordList (i : Input) : ByteList := ⟨324,24,i.record⟩

private theorem logical_word (m : Arm64.Memory) (a : Address) (off : Nat) :
    m.read64 (a + BitVec.ofNat 64 off) =
      word64 (fun i => m.read8 (a + BitVec.ofNat 64 i)) off := by
  simp only [word64,BitVec.ofNat_add,← BitVec.add_assoc]
  rfl

theorem decoder_buffers (site : AtChild base l q .decode u) (v : l.Valid msg)
    (work : q.work = l.scratch.base) (dec : Decoded i)
    (rawAt : EmbeddedAt l i (ramView p u))
    (header : (ramView p u).read64 (arena l).base = 10240)
    (virtual : VirtualState layout u cpu)
    (back : ∀ a, (embedded l).Contains a ∨ (arena l).Contains a →
      layout.observed a ∧ layout.backing a = p.physical a)
    (read : ∀ a, (embedded l).Contains a ∨ (arena l).Contains a ∨ (publication l).Contains a ∨
      (childArea (callSP l) 2064).Contains a → cpu.mem.canRead a 1 = true)
    (write : ∀ a, (arena l).Contains a ∨ (publication l).Contains a ∨ (childArea (callSP l) 2064).Contains a →
      cpu.mem.canWrite a 1 = true) (even : (sitePC base (resumeSite .decode)).toNat % 2 = 0) :
    Buffers cpu (recordList i) 10240 := by
  obtain ⟨arg1,arg2,arg3⟩ := record_args site work
  have small := dec.record_size.2
  have regs := virtual.regs
  have ptr : cpu.reg 10 = (embedded l).base := by
    have r : (u.regs.get? .x10).map id = some (cpu.reg 10) := regs.gprs 10
    rw [Option.map_id,arg1] at r
    exact Option.some.inj r.symm
  have tmp : cpu.reg 11 = (arena l).base := by
    have r : (u.regs.get? .x11).map id = some (cpu.reg 11) := regs.gprs 11
    rw [Option.map_id,arg2] at r
    exact Option.some.inj r.symm
  have out : cpu.reg 12 = (publication l).base := by
    have r : (u.regs.get? .x12).map id = some (cpu.reg 12) := regs.gprs 12
    rw [Option.map_id,arg3] at r
    exact Option.some.inj r.symm
  have sp : cpu.reg 2 = (callSP l) := by
    have r : (u.regs.get? .x2).map id = some (cpu.reg 2) := regs.gprs 2
    rw [Option.map_id,site.sp] at r
    exact Option.some.inj r.symm
  have ret : cpu.reg 1 = sitePC base (resumeSite .decode) := by
    have r : (u.regs.get? .x1).map id = some (cpu.reg 1) := regs.gprs 1
    rw [Option.map_id,site.link] at r
    exact Option.some.inj r.symm
  have same (a : Address) (hit : (embedded l).Contains a ∨ (arena l).Contains a) :
      cpu.mem.read8 a = (view p u).byteAt a := by
    obtain ⟨observed,eq⟩ := back a hit
    rw [← virtual.ram a observed,eq]
    rfl
  have raw : EmbeddedAt l i cpu.mem :=
    rawAt.preserve v dec (fun a hit => same a (.inl hit))
  have input : inputBuffer cpu (recordList i) = (embedded l) := by rw [inputBuffer,ptr]; rfl
  have scratch : scratchBuffer cpu 10240 = (arena l) := by rw [scratchBuffer,tmp]; rfl
  have output : outputBuffer cpu = (publication l) := by rw [outputBuffer,out]; rfl
  have stackEq : stackBuffer cpu = (childArea (callSP l) 2064) := by
    rw [stackBuffer,sp]; rfl
  have regions := record_areas v 2064 (by decide)
  have room := regions.room
  have align := site.aligned
  have cap : capacity cpu = BitVec.ofNat 64 10240 := by
    rw [capacity,tmp]
    apply Eq.trans _ header
    have eq (i : Nat) (hi : i < 8) :=
      same _ (Or.inr (arena_head v hi))
    change cpu.mem.read64 (arena l).base = (ramView p u).read64 (arena l).base
    have val := OnAddNode.ARM64.load64 (ramView p u) (arena l).base 0
    have logical := logical_word cpu.mem (arena l).base 0
    simp only [BitVec.add_zero] at logical val
    rw [logical,val]
    unfold word64 OnAddNode.ARM64.atBase
    simp only [Nat.zero_add]
    rw [eq 0 (by decide),eq 1 (by decide),eq 2 (by decide),eq 3 (by decide),
      eq 4 (by decide),eq 5 (by decide),eq 6 (by decide),eq 7 (by decide)]
    rfl
  refine ⟨⟨by change 24 ≤ 24; decide,by change 24%8 = 0; decide,by change 24 ≤ 324; decide,?_⟩,?_,?_,?_,by decide,cap,by decide,?_,?_,?_,?_,?_,?_,
    ?_,?_,?_,?_,?_,?_⟩
  · change i.record.size ≤ 324 - 24; omega
  · rw [input]; exact ⟨regions.record.1,fun a hit => read a (.inl hit)⟩
  · rw [ptr]
    refine ⟨?_,(logical_word cpu.mem (embedded l).base 8).trans raw.offset,
      (logical_word cpu.mem (embedded l).base 16).trans raw.count,?_⟩
    · have word := (logical_word cpu.mem (embedded l).base 0).trans raw.capacity
      simpa using word
    · intro j
      rw [getElem!_pos (recordList i).bytes j.val j.isLt]
      exact raw.payload j
  · rw [scratch]
    exact ⟨⟨regions.scratch.1,fun a hit => read a (.inr (.inl hit))⟩,fun a hit => write a (.inl hit)⟩
  · rw [output]
    exact ⟨⟨regions.output.1,fun a hit => read a (.inr (.inr (.inl hit)))⟩,fun a hit => write a (.inr (.inl hit))⟩
  · rw [stackEq]
    exact ⟨⟨regions.stack.1,fun a hit => read a (.inr (.inr (.inr hit)))⟩,fun a hit => write a (.inr (.inr hit))⟩
  · rw [sp]; exact room
  · rw [sp]; exact align
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · rw [ptr]; exact regions.align.1
    · rw [tmp]; exact regions.align.2.1
    · rw [out]; exact regions.align.2.2
  · rw [ret]; exact even
  · rw [input,scratch]; exact regions.recordScratch
  · rw [input,output]; exact regions.recordOutput
  · rw [input,stackEq]; exact regions.recordStack
  · rw [scratch,output]; exact regions.scratchOutput
  · rw [scratch,stackEq]; exact regions.scratchStack
  · rw [output,stackEq]; exact regions.outputStack

end Discv5.OnHandshake.RISCV64
