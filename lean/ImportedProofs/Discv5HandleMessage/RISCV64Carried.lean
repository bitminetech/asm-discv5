import ImportedProofs.Discv5HandleMessage.RISCV64Resident

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 225000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}


open PacketEncode.RISCV64 (fixedRegs)
open OnPong.RISCV64 (Returned)
variable {t u : Machine} {q v w : Address}

structure Carried (s t : Machine) : Prop where
  work : t.regs.get? .x26 = s.regs.get? .x26
  label : t.regs.get? .x20 = s.regs.get? .x20
  sp : t.regs.get? .x2 = s.regs.get? .x2
  fixed : fixedRegs t = fixedRegs s
  regs : Resident s → Resident t

theorem Carried.trans (h : Carried s t) (k : Carried t u) : Carried s u :=
  ⟨k.work.trans h.work,k.label.trans h.label,k.sp.trans h.sp,k.fixed.trans h.fixed,k.regs ∘ h.regs⟩

theorem Carried.tagged (h : Carried s t) (a : Tagged l tag s) : Tagged l tag t :=
  ⟨h.work.trans a.work,h.label.trans a.label⟩

private theorem root_resident
    (state : t = (decodeFailedState base v s) ∨ t = rootState base l 1#64 (decodeFailedState base v s) ∨
      t = rootState base l 2#64 (decodeFailedState base v s)) : Resident s → Resident t := by
  intro a
  rcases state with rfl | rfl | rfl <;> simp only [rootState,scalarRootState,rootKindState,rootBaseState,rootOffsetState,tableBaseState,decodeFailedState] <;>
    (with_reducible (repeat first | apply Resident.advance | apply Resident.branch)) <;> exact a

private theorem field_resident
    (state : t = missingIdState base q s ∨ t = kindState base q 2#64 s ∨
      t = checkSizeState base w (kindState base q 1#64 s)) : Resident s → Resident t := by
  intro a
  rcases state with rfl | rfl | rfl <;> simp only [checkSizeState,longIdState,idLengthState,kindState,checkKindState,nestedIdState,idKindState,idBaseState,missingIdState] <;>
    (with_reducible (repeat first | apply Resident.advance | apply Resident.branch)) <;> exact a

theorem root_carried
    (state : t = (decodeFailedState base v s) ∨ t = rootState base l 1#64 (decodeFailedState base v s) ∨
      t = rootState base l 2#64 (decodeFailedState base v s)) : Carried s t := by
  have saved := root_resident state
  rcases state with rfl | rfl | rfl <;>
    refine ⟨?_,?_,?_,Prod.ext ?_ ?_,saved⟩ <;>
    simp (disch := decide) only [fixedRegs,rootState,scalarRootState,rootKindState,rootBaseState,
      rootOffsetState,tableBaseState,decodeFailedState,advance_other,branchState,read_put_other]

theorem field_carried
    (state : t = missingIdState base q s ∨ t = kindState base q 2#64 s ∨
      t = checkSizeState base w (kindState base q 1#64 s)) : Carried s t := by
  have saved := field_resident state
  rcases state with rfl | rfl | rfl <;>
    refine ⟨?_,?_,?_,Prod.ext ?_ ?_,saved⟩ <;>
    simp (disch := decide) only [fixedRegs,checkSizeState,longIdState,idLengthState,kindState,
      checkKindState,nestedIdState,idKindState,idBaseState,missingIdState,advance_other,branchState,read_put_other]

theorem after_call {dest back : Address}
    (ret : Returned (called s dest back) t) :
    t.regs.get? .PC = some back ∧ Carried s t := by
  have lr : (called s dest back).regs.get? .x1 = some back :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have work := ret.saved 11 (by decide)
  have label := ret.saved 5 (by decide)
  have sp := ret.sp
  have fx := ret.fixed
  simp (disch := decide) only [called,fixedRegs,savedGpr,read_put_other] at work label sp fx
  refine ⟨?_,work,label,sp,fx,fun a => a.call.returned ret⟩
  rw [ret.pc,link,lr]; rfl

theorem lookup_carried (ret : Returned (lookupState base l s) t) : Carried s t := by
  have prep : Carried s (fieldArgsState base l.scratch.base s) := by
    refine ⟨?_,?_,?_,Prod.ext ?_ ?_,fun a => a.advance.advance⟩ <;>
      simp (disch := decide) only [fixedRegs,fieldArgsState,advance_other]
  exact prep.trans (after_call (s := fieldArgsState base l.scratch.base s) ret).2

theorem decoder_carried {pl : Rlp.Baseline.Placement}
    (ret : Returned (decodeCall base pl (enterState p base l s)) t) :
    t.regs.get? .PC = some (sitePC base 45) ∧ Carried s t := by
  have prep : Carried s (enterState p base l s) := by
    refine ⟨?_,?_,?_,Prod.ext ?_ ?_,fun a => a.advance.advance.advance.advance.advance.store.advance⟩ <;>
      simp (disch := decide) only [fixedRegs,enterState,decodeArgsState,itemsCapacityState,itemsState,stored_reg,advance_other]
  obtain ⟨pc,post⟩ := after_call (s := enterState p base l s) ret
  exact ⟨pc,prep.trans post⟩

end Discv5.HandleMessage.RISCV64
