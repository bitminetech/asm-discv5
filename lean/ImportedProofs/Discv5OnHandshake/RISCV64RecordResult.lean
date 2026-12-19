import ImportedProofs.Discv5OnHandshake.RISCV64RecordEntry
import ImportedProofs.Discv5OnHandshake.RecordFrame

namespace Discv5.OnHandshake.RISCV64
open SendMessage (Layout)
open OnAddNode (decoder_decision Slice)
open PacketEncode.RISCV64 (ramView)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.ENRDecode.RISCV64 (LinkedImage Lane outcomeStatus)
open Discv5.Reseed.RISCV64 (VirtualState)
open Crypto.RISCV64 (CPU)

theorem record_result {l : Layout} {i : Input} {msg : SendMessage.Input} {p : Placement} {last : Machine} {linked : LinkedImage}
    {x : Lane linked (recordList i) 10240} {cpu : CPU} (v : l.Valid msg) (small : i.record.size ≤ 300)
    (virtual : VirtualState x.layout last cpu)
    (output : x.s.reg 12 = (publication l).base)
    (back : ∀ a, (publication l).Contains a → x.layout.observed a ∧ x.layout.backing a = p.physical a)
    (ok : x.Published cpu) :
    last.regs.get? .x10 = some (cpu.reg 10) ∧
    RecordResult l i (cpu.reg 10) (ramView p last) := by
  have reg : (last.regs.get? .x10).map id = some (cpu.reg 10) := virtual.regs.gprs 10
  rw [Option.map_id] at reg
  refine ⟨reg,decoder_decision small ?_ ?_⟩
  · have status : cpu.reg 10 = outcomeStatus (ENRDecode.reference 10240 i.record) := ok.1
    rw [status]
    cases ENRDecode.reference 10240 i.record <;> rfl
  · intro r checked
    have raw := ok.2.2 r checked
    rw [output] at raw
    refine ⟨_,raw,Slice.fromList (n := 3208) ?_⟩
    rw [AES128GHASH.RV64.octets,List.map_map]
    apply List.map_congr_left
    intro j hj
    have inside := Crypto.ARM64.Imported.caller_region_contains_offset _ (record_areas v 2064 (by decide)).output.1 j (List.mem_range.mp hj)
    obtain ⟨obs,eq⟩ := back _ inside
    have byte := virtual.ram _ obs
    rw [eq] at byte
    exact byte

end Discv5.OnHandshake.RISCV64
