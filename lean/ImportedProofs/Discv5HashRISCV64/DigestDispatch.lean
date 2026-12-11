import ImportedProofs.Discv5HashRISCV64.VirtualCall
import ImportedProofs.Discv5HashRISCV64.Linear
import ImportedProofs.Discv5HashRISCV64.PrefixAccess

namespace Discv5.Hash.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site)
open Discv5.Reseed.RISCV64 (dataTrace)

set_option maxHeartbeats 2500000
set_option maxRecDepth 1000000

def digestArgOps : List Instruction :=
  [⟨.addi 10 2 112,2⟩, ⟨.add 11 0 9,2⟩]

theorem digest_arg_ops (linked : LinkedImage) :
    (digestArgsBlock linked).filterMap projectedInstruction = digestArgOps := by cases linked <;> rfl

def digestArgs (s : CPU) : CPU := run digestArgOps s

theorem digest_arg_effects (s : CPU) :
    (digestArgs s).reg 2 = s.reg 2 ∧ (digestArgs s).reg 18 = s.reg 18 ∧
    (digestArgs s).reg 10 = s.reg 2 + 112#64 ∧ (digestArgs s).reg 11 = s.reg 9 ∧
    (digestArgs s).mem = s.mem := by
  simp (config := {decide := true}) only [digestArgs,digestArgOps,run,List.foldl_cons,List.foldl_nil,
    Instruction.step,reg_put,reg_advance,memory_put,memory_advance,reg_zero,if_true,if_false]
  exact ⟨True.intro,True.intro,rfl,BitVec.zero_add _,True.intro⟩

theorem digest_args_logical {linked : LinkedImage} {s : CPU}
    (loaded : WrapperLoaded linked (wrappedAddress linked) s.mem)
    (executable : s.mem.canExec (wrappedAddress linked) 104 = true)
    (atResume : s.pc = resumePC linked .copy) :
    LogicalLocalPath linked (wrappedAddress linked) s (digestArgsBlock linked) (digestArgs s) ∧
      (digestArgs s).pc = wrappedAddress linked + 58#64 := by
  have noData : Discv5.Reseed.RISCV64.dataTrace
      ((digestArgsBlock linked).filterMap projectedInstruction) s = [] := by
    rw [digest_arg_ops]
    rfl
  have memory : LinearMemory linked (wrappedAddress linked) s (digestArgsBlock linked) :=
    LinearMemory.of_trace (linear_spans linked).2.1 loaded executable
      (fun _ hit => by rw [noData] at hit; exact False.elim (List.not_mem_nil hit))
  have members : ∀ site ∈ digestArgsBlock linked, site ∈ sites linked :=
    fun _ hit => List.mem_of_mem_drop (List.mem_of_mem_take hit)
  have fits : (wrappedAddress linked).toNat + 104 ≤ 2^64 := by cases linked <;> decide +kernel
  have align : (wrappedAddress linked).toNat % 4 = 0 := by cases linked <;> decide +kernel
  have first : s.pc = wrappedAddress linked + BitVec.ofNat 64 54 := by cases linked <;> exact atResume
  obtain ⟨replay,pc⟩ := memory.replay (linear_spans linked).2.1 members fits align first
  rw [digest_arg_ops] at replay pc
  exact ⟨replay,pc⟩

def selectorSite (linked : LinkedImage) : Site := siteAt linked 27

def digestKind (selector : Addr) : Target := if selector = 0#64 then .sha else .keccak

def selectorOp : Op := .branch .ne 18 0 10

def afterSelector (s : CPU) : CPU := (⟨selectorOp,4⟩ : Instruction).step s

theorem selector_correct {linked : LinkedImage} {s : CPU}
    (loaded : WrapperLoaded linked (wrappedAddress linked) s.mem)
    (executable : s.mem.canExec (wrappedAddress linked) 104 = true)
    (pos : s.pc = wrappedAddress linked + 58#64) :
    LogicalLocalPath linked (wrappedAddress linked) s [selectorSite linked] (afterSelector s) ∧
      (afterSelector s).pc = callPC linked (digestKind (s.reg 18)) ∧
      (afterSelector s).regs = s.regs ∧ (afterSelector s).mem = s.mem := by
  have member := site_mem linked 27
  have pcSite : s.pc = wrappedAddress linked + BitVec.ofNat 64 (selectorSite linked).offset := by
    cases linked <;> exact pos
  have fit : (wrappedAddress linked).toNat + 104 ≤ 2^64 := by cases linked <;> decide +kernel
  have aligned : (wrappedAddress linked).toNat % 4 = 0 := by cases linked <;> decide +kernel
  obtain ⟨even,exec⟩ := localFetchPermissions member pcSite fit aligned loaded executable
  have bits : instructionBits s.mem s.pc = (selectorSite linked).encoding.fetchResult := by
    rw [pcSite,selectorSite,fetchWord member loaded]
    cases (selectorSite linked).encoding <;> rfl
  have projected : scalarOp (selectorSite linked).instr = some selectorOp := by cases linked <;> rfl
  have good : validOperands selectorOp = true := by decide +kernel
  have width : (selectorSite linked).encoding.width = 4 := by cases linked <;> rfl
  refine ⟨?_,?_⟩
  · have replay : LogicalLocalPath linked (wrappedAddress linked) s [selectorSite linked]
        ((⟨selectorOp,(selectorSite linked).encoding.width⟩ : Instruction).step s) :=
      .cons ⟨member,pcSite,projected,even,exec,bits,good, fun _ h => False.elim (List.not_mem_nil h)⟩ (.nil _)
    simpa only [width,afterSelector] using replay
  · unfold afterSelector selectorOp
    simp only [Instruction.step,reg_zero]
    by_cases choice : s.reg 18#5 = 0#64
    · simp [Branch.taken, choice, digestKind, pos, CPU.advance]
      cases linked <;> rfl
    · simp [Branch.taken, choice, digestKind, pos]
      cases linked <;> rfl

end Discv5.Hash.RISCV64
