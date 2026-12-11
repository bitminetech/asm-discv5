import ImportedProofs.Discv5HashRISCV64.RestoreLogical
import ImportedProofs.Discv5HashRISCV64.DigestDispatch

namespace Discv5.Hash.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site)
set_option maxHeartbeats 6500000

theorem single_logical {linked : LinkedImage} {s : CPU} {site : Site} {op : Op}
    (member : site ∈ sites linked)
    (position : s.pc = wrappedAddress linked + BitVec.ofNat 64 site.offset)
    (projected : scalarOp site.instr = some op)
    (valid : validOperands op = true)
    (allowed : ∀ a ∈ op.accesses s, a.permitted s.mem = true)
    (loaded : WrapperLoaded linked (wrappedAddress linked) s.mem)
    (executable : s.mem.canExec (wrappedAddress linked) 104 = true) :
    LogicalLocalPath linked (wrappedAddress linked) s [site]
      ((⟨op,site.encoding.width⟩ : Instruction).step s) := by
  have fit : (wrappedAddress linked).toNat + 104 ≤ 2^64 := by cases linked <;> decide +kernel
  have align : (wrappedAddress linked).toNat % 4 = 0 := by cases linked <;> decide +kernel
  obtain ⟨even,exec⟩ := localFetchPermissions member position fit align loaded executable
  have bits : instructionBits s.mem s.pc = site.encoding.fetchResult := by
    rw [position,fetchWord member loaded]
    cases site.encoding <;> rfl
  exact .cons ⟨member, position, projected, even, exec, bits, valid, allowed⟩ (.nil _)

theorem sha_resume_logical {linked : LinkedImage} {s : CPU}
    (atResume : s.pc = resumePC linked .sha)
    (loaded : WrapperLoaded linked (wrappedAddress linked) s.mem)
    (executable : s.mem.canExec (wrappedAddress linked) 104 = true) :
    let resumed := (⟨.jump 6,2⟩ : Instruction).step s
    LogicalLocalPath linked (wrappedAddress linked) s [siteAt linked 29] resumed ∧
      resumed.pc = wrappedAddress linked + 72#64 ∧ resumed.regs = s.regs ∧ resumed.mem = s.mem := by
  have pos : s.pc = wrappedAddress linked + BitVec.ofNat 64 (siteAt linked 29).offset := by
    cases linked <;> exact atResume
  have projected : scalarOp (siteAt linked 29).instr = some (.jump 6) := by cases linked <;> rfl
  have wide : (siteAt linked 29).encoding.width = 2 := by cases linked <;> rfl
  refine ⟨?_, ?_, rfl, rfl⟩
  · simpa only [wide] using single_logical (site_mem linked 29) pos projected (by decide +kernel)
      (fun _ hit => False.elim (List.not_mem_nil hit)) loaded executable
  · change s.pc + 6#64 = _
    rw [atResume]
    cases linked <;> rfl

theorem restore_logical {linked : LinkedImage} {s : CPU}
    (atRestore : s.pc = wrappedAddress linked + 72#64)
    (loaded : WrapperLoaded linked (wrappedAddress linked) s.mem)
    (executable : s.mem.canExec (wrappedAddress linked) 104 = true)
    (aligned : (s.reg 2).toNat % 16 = 0)
    (granted : ∀ a ∈ saveLocations, s.mem.canRead (s.reg 2 + BitVec.ofNat 64 a.2) 8 = true) :
    let preReturn := run (((endBlock linked).take 14).filterMap projectedInstruction) s
    LogicalLocalPath linked (wrappedAddress linked) s ((endBlock linked).take 14) preReturn ∧
      LogicalLocalPath linked (wrappedAddress linked) preReturn [siteAt linked 45] (restored linked s) ∧
      preReturn.pc = wrappedAddress linked + 100#64 := by
  let block := (endBlock linked).take 14
  let preReturn := run (block.filterMap projectedInstruction) s
  have fit : (wrappedAddress linked).toNat + 104 ≤ 2^64 := by cases linked <;> decide +kernel
  have align : (wrappedAddress linked).toNat % 4 = 0 := by cases linked <;> decide +kernel
  have members : ∀ site ∈ block, site ∈ sites linked :=
    fun _ hit => List.mem_of_mem_drop (List.mem_of_mem_take hit)
  have order := (linear_spans linked).2.2
  have staged := LinearMemory.of_trace order loaded executable (restore_prefix_permissions linked aligned granted)
  obtain ⟨prefixPath, next⟩ := staged.replay order members fit align atRestore
  have hmem : preReturn.mem = s.mem := restore_prefix_memory linked s
  obtain ⟨member,offset,projected,valid⟩ := restores_return_complete linked
  have atReturn : preReturn.pc = wrappedAddress linked + BitVec.ofNat 64 (siteAt linked 45).offset := by
    rw [offset]
    exact next
  have endSplit : endBlock linked = block ++ [siteAt linked 45] := by cases linked <;> rfl
  have endState : restored linked s =
      (⟨.ret,(siteAt linked 45).encoding.width⟩ : Instruction).step preReturn := by
    rw [restored,restoreOps,endSplit,List.filterMap_append,Crypto.RISCV64.run_append]
    simp only [List.filterMap_cons, List.filterMap_nil, projectedInstruction, projected, Option.map_some]
    rfl
  exact ⟨prefixPath, endState ▸ single_logical member atReturn projected valid
    (fun _ hit => False.elim (List.not_mem_nil hit))
    (hmem.symm ▸ loaded) (hmem.symm ▸ executable),next⟩

end Discv5.Hash.RISCV64
