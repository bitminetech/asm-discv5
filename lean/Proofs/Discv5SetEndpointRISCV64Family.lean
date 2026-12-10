import Proofs.Discv5SetEndpointRISCV64Endpoint
import Proofs.Discv5SetEndpointRISCV64Control

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)

set_option linter.unusedSimpArgs false

theorem family_dispatch {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∃ trace t, Replay p base (link s) s trace t ∧
      (if family p s = 4#64 then Cursor p s base 20 t else Cursor p s base 32 t) ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some 0 ∧ t.regs.get? .x5 = some (family p s) ∧
      SavedPresent t ∧ t.mem = (spillMemory p s 13).mem := by
  obtain ⟨trace,u,start,c,r9,r18,r22,r5,r17,present,memory⟩ := load_family entry
  by_cases family4 : family p s = 4#64
  · obtain ⟨branch,next⟩ := c.notEqualAt (j := (20 : SiteIndex)) entry .x5 .x17 (family p s) 4 false 42
      (by simpa [prepared,Gpr.read,read_put_other] using r5)
      (by simpa [prepared,Gpr.read,read_put_other] using r17) rfl (by simp [family4]) rfl
    refine ⟨_,_,start.append branch,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa [family4] using next
    · simp [jumpTo,read_put_other,r9,r18,r22,r5,memory]
    · simp [jumpTo,read_put_other,r9,r18,r22,r5,memory]
    · simp [jumpTo,read_put_other,r9,r18,r22,r5,memory]
    · simp [jumpTo,read_put_other,r9,r18,r22,r5,memory]
    · exact (present.put .nextPC _).put .PC _
    exact memory
  · obtain ⟨branch,next⟩ := c.notEqualAt (j := (32 : SiteIndex)) entry .x5 .x17 (family p s) 4 true 42
      (by simpa [prepared,Gpr.read,read_put_other] using r5)
      (by simpa [prepared,Gpr.read,read_put_other] using r17) rfl (by simp [family4]) rfl
    refine ⟨_,_,start.append branch,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa [family4] using next
    · simp [jumpTo,read_put_other,r9,r18,r22,r5,memory]
    · simp [jumpTo,read_put_other,r9,r18,r22,r5,memory]
    · simp [jumpTo,read_put_other,r9,r18,r22,r5,memory]
    · simp [jumpTo,read_put_other,r9,r18,r22,r5,memory]
    · exact (present.put .nextPC _).put .PC _
    exact memory

end Discv5.SetEndpoint.RISCV64
