import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentPublicInput

namespace Discv5.MessageDecrypt.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Reference (AES128Key ByteList)
open Crypto.AES128GCMAE.RISCV64 (wrapperOutputCapacity)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory)

set_option maxRecDepth 24000
set_option maxHeartbeats 9000000

theorem reject_data (linked : LinkedImage) (s : CPU) :
    (wrapperObservations s [rejectStatusSite linked]).filter isData = [] := by
  rw [data_of_observations _ _ (reject_scalar linked)]
  cases linked <;> rfl

theorem finish_data (linked : LinkedImage) (s : CPU) :
    (wrapperObservations s [finalReturnSite linked]).filter isData = [] := by
  rw [data_of_observations _ _ (finish_scalar linked)]
  cases linked <;> rfl

theorem restore_data_public {linked : LinkedImage} {s t : CPU} (sp : s.reg 2#5 = t.reg 2#5) :
    (wrapperObservations s (restore linked)).filter isData =
      (wrapperObservations t (restore linked)).filter isData := by
  rw [data_of_observations _ _ (restore_scalar linked), data_of_observations _ _ (restore_scalar linked),
    restoration_trace, restoration_trace, sp]

theorem short_observations_public {layoutA layoutB : TranslatedMemory} {ordinaryA ordinaryB : Addr → Prop}
    {linked : LinkedImage} {s t : CPU} {scheduleA : PeerPlan layoutA ordinaryA} {scheduleB : PeerPlan layoutB ordinaryB}
    {tickA tickB : Nat} {x y retA retB : RegisterMachine} {a b : ByteList} {h j : Header} {k l : AES128Key}
    {capacity : Nat} {eventsA eventsB : List Access} (same : PublicInput s t a b h j k l capacity)
    (left : ParentGate linked s (guardEntry linked s) (guardChecked linked s) a h)
    (right : ParentGate linked t (guardEntry linked t) (guardChecked linked t) b j)
    (la : ShortRun layoutA ordinaryA linked s scheduleA tickA x retA eventsA)
    (rb : ShortRun layoutB ordinaryB linked t scheduleB tickB y retB eventsB) :
    eventsA = eventsB := by
  obtain ⟨r₁, p₁, u₁, reject₁, restore₁, return₁, trace₁⟩ := la
  obtain ⟨r₂, p₂, u₂, reject₂, restore₂, return₂, trace₂⟩ := rb
  have status := joined_access_public reject₁ reject₂ ((reject_data _ _).trans (reject_data _ _).symm)
  have stack : privateStack s = privateStack t := by simp [privateStack, same.sp]
  have regs : (guardChecked linked s).reg 2#5 = (guardChecked linked t).reg 2#5 :=
    left.sp.trans (stack.trans right.sp.symm)
  have sp : (restoreRights s (rejectStatus.step (guardChecked linked s))).reg 2#5 =
      (restoreRights t (rejectStatus.step (guardChecked linked t))).reg 2#5 := by
    change (rejectStatus.step (guardChecked linked s)).reg 2#5 = (rejectStatus.step (guardChecked linked t)).reg 2#5
    simpa [rejectStatus, Instruction.step, reg_put, reg_advance] using regs
  have restoration := joined_access_public restore₁ restore₂ (restore_data_public sp)
  have finish := joined_access_public return₁ return₂ ((finish_data _ _).trans (finish_data _ _).symm)
  simp only [trace₁, trace₂, shortEvents, returnEvents, status, restoration, finish]

theorem long_observations_public {layoutA layoutB : TranslatedMemory} {ordinaryA ordinaryB : Addr → Prop}
    {linked : LinkedImage} {s t : CPU} {scheduleA : PeerPlan layoutA ordinaryA} {scheduleB : PeerPlan layoutB ordinaryB}
    {tickA tickB : Nat} {x y retA retB : RegisterMachine} {a b : ByteList} {h j : Header} {k l : AES128Key}
    {capacity : Nat} {eventsA eventsB : List Access} (same : PublicInput s t a b h j k l capacity)
    (left : ParentEntry linked s a h k capacity) (right : ParentEntry linked t b j l capacity)
    (enough : 17 ≤ (sealed a.bytes h).size)
    (la : LongRun layoutA ordinaryA linked s a h k capacity scheduleA tickA x retA eventsA)
    (rb : LongRun layoutB ordinaryB linked t b j l capacity scheduleB tickB y retB eventsB) :
    eventsA = eventsB := by
  obtain ⟨_,_,_,_,_,_,c₁,o₁,_,call₁,events₁, prep₁,_,_,_,enter₁,_, regs₁,cap₁,_,_,_,_,_,sealed₁,aad₁,ref₁,shape₁,_,_,_,status₁,
    _,_,u₁,_,restore₁,return₁,stack₁,trace₁⟩ := la
  obtain ⟨_,_,_,_,_,_,c₂,o₂,_,call₂,events₂, prep₂,_,_,_,enter₂,_, regs₂,cap₂,_,_,_,_,_,sealed₂,aad₂,ref₂,shape₂,_,_,_,status₂,
    _,_,u₂,_,restore₂,return₂,stack₂,trace₂⟩ := rb
  obtain ⟨⟨sp,pkt⟩,dst,src⟩ := copy_args_public same left right enough
  have prepare := joined_access_public prep₁ prep₂ (by
    rw [data_of_observations _ _ (before_copy_scalar linked), data_of_observations _ _ (before_copy_scalar linked),
      copy_prepare_observations, copy_prepare_observations, sp, pkt])
  have enter := joined_access_public enter₁ enter₂ (by
    rw [data_of_observations _ _ (before_open_scalar linked), data_of_observations _ _ (before_open_scalar linked),
      open_prepare_observations, open_prepare_observations])
  have enough₂ : 17 ≤ (sealed b.bytes j).size := same.input ▸ enough
  have accept := call_success_public left.matched right.matched enough enough₂ same.success
  have regPublic (r : Reg) (hit : r ∈ ([1#5,2#5,10#5,11#5,12#5,13#5,14#5] : List Reg)) :
      call₁.cpu.reg r = call₂.cpu.reg r := by
    rw [regs₁.2, regs₂.2]
    exact public_open_registers same regs₁.1 regs₂.1 r hit
  have publicCall : Open.SamePublic call₁ call₂ := by
    refine ⟨regPublic, BitVec.eq_of_toNat_eq (cap₁.trans cap₂.symm), ?_, ?_, ?_, ?_, ?_⟩
    · rw [sealed₁, sealed₂]; exact same.input
    · rw [sealed₁, sealed₂]; rfl
    · rw [aad₁, aad₂]; exact same.associated
    · rw [aad₁, aad₂]; rfl
    · rw [ref₁, ref₂]; exact accept
  have child := Open.invocation_trace_public publicCall shape₁ shape₂
  have code : o₁.reg 10#5 = o₂.reg 10#5 := by
    rw [status₁, status₂, ref₁, ref₂, opened_status_public same.input accept]
  have status : statusSites linked o₁ = statusSites linked o₂ := by simp only [statusSites, code]
  have stack : privateStack s = privateStack t := by simp [privateStack, same.sp]
  have restoreSP : (restoreRights s (translateNative o₁)).reg 2#5 =
      (restoreRights t (translateNative o₂)).reg 2#5 := stack₁.trans (stack.trans stack₂.symm)
  have restoration := joined_access_public restore₁ restore₂ (restore_data_public restoreSP)
  have finish := joined_access_public return₁ return₂ ((finish_data _ _).trans (finish_data _ _).symm)
  simp only [trace₁,trace₂,longEvents,returnEvents,prepare,dst,src,same.input,enter,child,status,restoration,finish]

#print axioms short_observations_public
#print axioms long_observations_public
end Discv5.MessageDecrypt.RISCV64
