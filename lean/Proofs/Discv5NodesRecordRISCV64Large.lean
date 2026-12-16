import Proofs.Discv5NodesRecordRISCV64Inspect

namespace Discv5.NodesRecord.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.Bucket.RISCV64 (pushState advanceData OwnsPhysical)
open Discv5.NodeAdd.RISCV64 (branchState)

set_option maxRecDepth 45000
set_option maxHeartbeats 4800000

variable {l : Layout} {p : Placement} {s : Machine} {base : Address}

theorem large (v : l.Valid) (h : HeaderEntry l p s base) (d : Descriptor l)
    (length : mappedBytes (view p s) (l.item.base+16#64) 8 = d.length)
    (big : 300 < (total d.length).toNat) :
    (∀ dec ver input, NodesRecord.reference dec ver input l.descriptor = ignored input) ∧
    ∃ t, BodyReplay base (link s) s (inspectTrace l s base d.length ++ exitTrace s base) t ∧
      Live p s t ∧ t.regs.get? .PC = some (link s) ∧ t.regs.get? .x10 = s.regs.get? .x10 ∧
      t.regs.get? .x2 = s.regs.get? .x2 ∧ (∀ i < 13, savedGpr t i = savedGpr s i) ∧
      (∀ physical, ¬OwnsPhysical p s physical → t.mem[physical.toNat]? = s.mem[physical.toNat]?) ∧
      (inspectTrace l s base d.length ++ exitTrace s base).length ≤ 68 := by
  have long : 55 < d.length.toNat := by
    rw [d.size v,d.view.size] at big
    have := (width_bounds d.length).2
    omega
  obtain ⟨u,path,done⟩ := inspect v h d length
  have cursor := done.pc
  rw [totalTarget,if_pos big] at cursor
  have bound : (inspectTrace l s base d.length ++ exitTrace s base).length ≤ 68 := by
    rw [inspectTrace,if_pos long]
    have loops := RLPHeader.lengthBytes_bound d.length
    simp only [List.length_append,longTrace,List.length_cons,loopTrace_length]
    change 21 + (4 + (3 * RLPHeader.lengthBytes d.length + 1 + 3)) + 15 ≤ 68
    omega
  have post := h.restore done.live done.loaded (fun _ _ => by rw [done.mem])
  obtain ⟨t,last,frame,unchanged,ret,x10,x2,regs⟩ := finish h.save post cursor done.sp
  refine ⟨d.oversized v big,t,path.append last,after_restore done.live frame.stable,ret,x10.trans done.arg,
    x2,regs,?_,bound⟩
  intro physical outside
  rw [unchanged,done.mem]
  exact (setup h.save).2.outside physical outside

end Discv5.NodesRecord.RISCV64
