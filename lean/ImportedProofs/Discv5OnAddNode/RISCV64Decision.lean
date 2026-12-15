import ImportedProofs.Discv5OnAddNode.RISCV64Buffers
import ImportedProofs.Discv5OnAddNode.Decision

namespace Discv5.OnAddNode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.ENRDecode.RISCV64 (LinkedImage Lane outcomeStatus)
open Discv5.Reseed.RISCV64 (VirtualState)
open Crypto.RISCV64 (CPU)

theorem decoder_result {l : Layout} {p : Placement} {last : Machine} {linked : LinkedImage}
    {x : Lane linked (recordList l) 10240} {cpu : CPU} (v : l.Valid) (small : l.wire.size ≤ 300)
    (virtual : VirtualState x.layout last cpu)
    (output : x.s.reg 12 = l.output.base)
    (back : ∀ a, l.output.Contains a → x.layout.observed a ∧ x.layout.backing a = p.physical a)
    (ok : x.Published cpu) :
    last.regs.get? .x10 = some (cpu.reg 10) ∧
    Decoded l.wire (cpu.reg 10) (atBase (view p last) l.output.base) := by
  have reg : (last.regs.get? .x10).map id = some (cpu.reg 10) := virtual.regs.gprs 10
  rw [Option.map_id] at reg
  refine ⟨reg,decoder_decision small ?_ ?_⟩
  · have status : cpu.reg 10 = outcomeStatus (ENRDecode.reference 10240 l.wire) := ok.1
    rw [status]
    cases ENRDecode.reference 10240 l.wire <;> rfl
  · intro r checked
    have raw := ok.2.2 r checked
    rw [output] at raw
    refine ⟨_,raw,Slice.fromList (n := 3208) ?_⟩
    rw [AES128GHASH.RV64.octets,List.map_map]
    apply List.map_congr_left
    intro i hi
    have inside := offset_in_region (Layout.output_inside v).1 (i := i) (List.mem_range.mp hi)
    obtain ⟨obs,eq⟩ := back _ inside
    have byte := virtual.ram _ obs
    rw [eq] at byte
    exact byte

end Discv5.OnAddNode.RISCV64
