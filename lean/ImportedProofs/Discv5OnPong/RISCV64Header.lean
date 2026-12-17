import ImportedProofs.Discv5OnPong.RISCV64SaveArgs
noncomputable section

namespace Discv5.OnPong.RISCV64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {n j : Nat} {q : Address}

variable {c : Driver p base l i d code initial}

theorem idSize_rule (o : Start p base l i d code initial)
    (ok : i.id.length = 8)
    (w : Inv p base l i d code initial .idSize s) (guard : Guard p base initial s)
    (read : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (l.scratch.base+72#64)) :
    Total (Step c) (Audit c) (.body .idSize) s (Inv p base l i d code initial .seqField) := by
  obtain ⟨h,clean,arg⟩ := w
  have data := o.before.keep clean
  have dataEq : (ramView p s).read64 (l.scratch.base+72#64) = (BitVec.ofNat 64 i.id.length) := by
    rw [← data.size,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    rfl
  have raw : mappedBytes (view p s) (l.scratch.base+72#64) 8 = (BitVec.ofNat 64 i.id.length) := by
    rw [← view_word]
    exact dataEq
  obtain ⟨pathA,keptA⟩ := readSize_run guard h.pc h.work read raw
  have stepA := travel_readSize base (BitVec.ofNat 64 i.id.length) s
  have pinsA := stepA.pins h (advance_pc _ _ _ _)
  have guardA := Guard.follow guard keptA stepA.mem
  have readVal : (readSizeState base (BitVec.ofNat 64 i.id.length) s).regs.get? .x5 = some (BitVec.ofNat 64 i.id.length) := by unfold readSizeState; exact advance_here _ _ _ _ (by decide)
  obtain ⟨path,_⟩ := idSize_run guardA pinsA.pc readVal
  have step := stepA.trans (travel_idSize base (BitVec.ofNat 64 i.id.length) (readSizeState base (BitVec.ofNat 64 i.id.length) s))
  have pins := step.pins h (branch_pc _ _)
  have branch : (BitVec.ofNat 64 i.id.length) = 8#64 := by
    rw [ok]
  have pick : idSizeTarget (BitVec.ofNat 64 i.id.length) = 18 := by simp [idSizeTarget,idSizeJump,branch]
  rw [pick] at pins
  apply local_step (pathA.append path) (by intro e; cases e)
  exact ⟨pins,by rw [step.data p]; exact clean,
    ok,
    by simp (disch := decide) only [idSizeState,branchState,readSizeState,advanceData,read_put_other]; exact arg⟩

theorem badId_rule (o : Start p base l i d code initial)
    (bad : ¬ (i.id.length = 8))
    (w : Inv p base l i d code initial .idSize s) (guard : Guard p base initial s)
    (read : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (l.scratch.base+72#64)) :
    Total (Step c) (Audit c) (.body .idSize) s (Inv p base l i d code initial .leave) := by
  obtain ⟨h,clean,arg⟩ := w
  have data := o.before.keep clean
  have dataEq : (ramView p s).read64 (l.scratch.base+72#64) = (BitVec.ofNat 64 i.id.length) := by
    rw [← data.size,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    rfl
  have raw : mappedBytes (view p s) (l.scratch.base+72#64) 8 = (BitVec.ofNat 64 i.id.length) := by
    rw [← view_word]
    exact dataEq
  obtain ⟨pathA,keptA⟩ := readSize_run guard h.pc h.work read raw
  have stepA := travel_readSize base (BitVec.ofNat 64 i.id.length) s
  have pinsA := stepA.pins h (advance_pc _ _ _ _)
  have guardA := Guard.follow guard keptA stepA.mem
  have readVal : (readSizeState base (BitVec.ofNat 64 i.id.length) s).regs.get? .x5 = some (BitVec.ofNat 64 i.id.length) := by unfold readSizeState; exact advance_here _ _ _ _ (by decide)
  obtain ⟨path,_⟩ := idSize_run guardA pinsA.pc readVal
  have step := stepA.trans (travel_idSize base (BitVec.ofNat 64 i.id.length) (readSizeState base (BitVec.ofNat 64 i.id.length) s))
  have pins := step.pins h (branch_pc _ _)
  have branch : (BitVec.ofNat 64 i.id.length) ≠ 8#64 := by
    intro h
    apply bad
    exact data.size.symm.trans (congrArg BitVec.toNat (dataEq.trans h))
  have pick : idSizeTarget (BitVec.ofNat 64 i.id.length) = 99 := by simp [idSizeTarget,idSizeJump,branch]
  rw [pick] at pins
  apply local_step (pathA.append path) (by intro e; cases e)
  exact ⟨pins,rejected (not_selected (.inl bad)) (by rw [step.data p]; exact clean)⟩

theorem ipKind_rule (o : Start p base l i d code initial)
    (ok : ipLength i.query ≠ none)
    (w : Inv p base l i d code initial .ipKind s) (guard : Guard p base initial s)
    (read : ∀ t, Kept s t → t.mem = s.mem → WordRead p t ((ipRoot l i.query)+0#64)) :
    Total (Step c) (Audit c) (.body .ipKind) s (Inv p base l i d code initial .four) := by
  obtain ⟨h,clean,selected,seq,req,live,value⟩ := w
  have data := o.before.keep clean
  have dataEq : (ramView p s).read64 (ipRoot l i.query) = ((ramView p s).read64 (ipRoot l i.query)) := rfl
  have raw : mappedBytes (view p s) ((ipRoot l i.query)+0#64) 8 = ((ramView p s).read64 (ipRoot l i.query)) := by
    rw [BitVec.add_zero,← view_word]
  obtain ⟨pathA,keptA⟩ := readKind_run guard h.pc value read raw
  have stepA := travel_readKind base (ipRoot l i.query) ((ramView p s).read64 (ipRoot l i.query)) s
  have pinsA := stepA.pins h (advance_pc _ _ _ _)
  have guardA := Guard.follow guard keptA stepA.mem
  have readVal : (readKindState base (ipRoot l i.query) ((ramView p s).read64 (ipRoot l i.query)) s).regs.get? .x5 = some ((ramView p s).read64 (ipRoot l i.query)) := by unfold readKindState; exact advance_here _ _ _ _ (by decide)
  obtain ⟨path,_⟩ := kind_run guardA pinsA.pc readVal
  have step := stepA.trans (travel_kind base ((ramView p s).read64 (ipRoot l i.query)) (readKindState base (ipRoot l i.query) ((ramView p s).read64 (ipRoot l i.query)) s))
  have pins := step.pins h (branch_pc _ _)
  have branch : ((ramView p s).read64 (ipRoot l i.query)) = 1#64 := by
    exact (data.decoded.ip_kind live).mpr ok
  have pick : kindTarget ((ramView p s).read64 (ipRoot l i.query)) = 43 := by simp [kindTarget,kindJump,branch]
  rw [pick] at pins
  apply local_step (pathA.append path) (by intro e; cases e)
  exact ⟨pins,by rw [step.data p]; exact clean,
    selected,
    by simp (disch := decide) only [kindState,branchState,readKindState,advanceData,read_put_other]; exact seq,
    by simp (disch := decide) only [kindState,branchState,readKindState,advanceData,read_put_other]; exact req,
    live,
    ok,
    by simp (disch := decide) only [kindState,branchState,readKindState,advanceData,read_put_other,read_put]⟩

theorem notBytes_rule (o : Start p base l i d code initial)
    (bad : ¬ (ipLength i.query ≠ none))
    (w : Inv p base l i d code initial .ipKind s) (guard : Guard p base initial s)
    (read : ∀ t, Kept s t → t.mem = s.mem → WordRead p t ((ipRoot l i.query)+0#64)) :
    Total (Step c) (Audit c) (.body .ipKind) s (Inv p base l i d code initial .retire) := by
  obtain ⟨h,clean,selected,seq,req,live,value⟩ := w
  have data := o.before.keep clean
  have dataEq : (ramView p s).read64 (ipRoot l i.query) = ((ramView p s).read64 (ipRoot l i.query)) := rfl
  have raw : mappedBytes (view p s) ((ipRoot l i.query)+0#64) 8 = ((ramView p s).read64 (ipRoot l i.query)) := by
    rw [BitVec.add_zero,← view_word]
  obtain ⟨pathA,keptA⟩ := readKind_run guard h.pc value read raw
  have stepA := travel_readKind base (ipRoot l i.query) ((ramView p s).read64 (ipRoot l i.query)) s
  have pinsA := stepA.pins h (advance_pc _ _ _ _)
  have guardA := Guard.follow guard keptA stepA.mem
  have readVal : (readKindState base (ipRoot l i.query) ((ramView p s).read64 (ipRoot l i.query)) s).regs.get? .x5 = some ((ramView p s).read64 (ipRoot l i.query)) := by unfold readKindState; exact advance_here _ _ _ _ (by decide)
  obtain ⟨path,_⟩ := kind_run guardA pinsA.pc readVal
  have step := stepA.trans (travel_kind base ((ramView p s).read64 (ipRoot l i.query)) (readKindState base (ipRoot l i.query) ((ramView p s).read64 (ipRoot l i.query)) s))
  have pins := step.pins h (branch_pc _ _)
  have branch : ((ramView p s).read64 (ipRoot l i.query)) ≠ 1#64 := by
    exact fun e => bad ((data.decoded.ip_kind live).mp e)
  have pick : kindTarget ((ramView p s).read64 (ipRoot l i.query)) = 82 := by simp [kindTarget,kindJump,branch]
  rw [pick] at pins
  apply local_step (pathA.append path) (by intro e; cases e)
  exact ⟨pins,selected,
    by simp (disch := decide) only [kindState,branchState,readKindState,advanceData,read_put_other]; exact seq,
    by simp (disch := decide) only [kindState,branchState,readKindState,advanceData,read_put_other]; exact req,
    skipped_ip (data.decoded.bad_kind live branch) (by rw [step.data p]; exact clean)⟩

end Discv5.OnPong.RISCV64
