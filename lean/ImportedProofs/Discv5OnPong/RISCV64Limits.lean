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

theorem portBound_rule (o : Start p base l i d code initial)
    (ok : (portOf i).toNat < 65536)
    (w : Inv p base l i d code initial .portBound s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .portBound) s (Inv p base l i d code initial .reserve) := by
  obtain ⟨h,clean,selected,seq,req,proper,ptr,size,decoded,value⟩ := w
  obtain ⟨pathA,keptA⟩ := takePort_run guard h.pc value
  have stepA := travel_takePort base (portOf i) s
  have pinsA := stepA.pins h (advance_pc _ _ _ _)
  have guardA := Guard.follow guard keptA stepA.mem
  have readVal : (takePortState base (portOf i) s).regs.get? .x23 = some (portOf i) := by unfold takePortState; exact advance_here _ _ _ _ (by decide)
  obtain ⟨path,_⟩ := badPort_run guardA pinsA.pc readVal
  have step := stepA.trans (travel_badPort base (portOf i) (takePortState base (portOf i) s))
  have pins := step.pins h (branch_pc _ _)
  have branch : ¬ (65536 ≤ (portOf i).toNat) := Nat.not_le.mpr ok
  have pick : badPortNext (portOf i) = 58 := by simp [badPortNext,branch]
  rw [pick] at pins
  apply local_step (pathA.append path) (by intro e; cases e)
  obtain ⟨loc,len⟩ := proper.locate o.before.decoded o.before.valid decoded ok
  exact ⟨pins,by rw [step.data p]; exact clean,
    selected,
    by simp (disch := decide) only [badPortState,branchState,takePortState,advanceData,read_put_other]; exact seq,
    by simp (disch := decide) only [badPortState,branchState,takePortState,advanceData,read_put_other]; exact req,
    loc,
    len,
    by simp (disch := decide) only [badPortState,branchState,takePortState,advanceData,read_put_other]; exact ptr,
    by simp (disch := decide) only [badPortState,branchState,takePortState,advanceData,read_put_other]; exact size,
    by simp (disch := decide) only [badPortState,branchState,takePortState,advanceData,read_put_other,read_put]⟩

theorem outOfRange_rule (_o : Start p base l i d code initial)
    (bad : ¬ ((portOf i).toNat < 65536))
    (w : Inv p base l i d code initial .portBound s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .portBound) s (Inv p base l i d code initial .retire) := by
  obtain ⟨h,clean,selected,seq,req,proper,ptr,size,decoded,value⟩ := w
  obtain ⟨pathA,keptA⟩ := takePort_run guard h.pc value
  have stepA := travel_takePort base (portOf i) s
  have pinsA := stepA.pins h (advance_pc _ _ _ _)
  have guardA := Guard.follow guard keptA stepA.mem
  have readVal : (takePortState base (portOf i) s).regs.get? .x23 = some (portOf i) := by unfold takePortState; exact advance_here _ _ _ _ (by decide)
  obtain ⟨path,_⟩ := badPort_run guardA pinsA.pc readVal
  have step := stepA.trans (travel_badPort base (portOf i) (takePortState base (portOf i) s))
  have pins := step.pins h (branch_pc _ _)
  have branch : 65536 ≤ (portOf i).toNat := Nat.le_of_not_gt bad
  have pick : badPortNext (portOf i) = 82 := by simp [badPortNext,branch]
  rw [pick] at pins
  apply local_step (pathA.append path) (by intro e; cases e)
  exact ⟨pins,selected,
    by simp (disch := decide) only [badPortState,branchState,takePortState,advanceData,read_put_other]; exact seq,
    by simp (disch := decide) only [badPortState,branchState,takePortState,advanceData,read_put_other]; exact req,
    skipped_port (.inr bad) (by rw [step.data p]; exact clean)⟩

theorem compare_rule (o : Start p base l i d code initial)
    (ok : (i.stored (peerOf i)).toNat < (sequenceOf i).toNat)
    (w : Inv p base l i d code initial .compare s) (guard : Guard p base initial s)
    (read : ∀ t, Kept s t → t.mem = s.mem → WordRead p t ((member l (peerOf i))+112#64)) :
    Total (Step c) (Audit c) (.body .compare) s (Inv p base l i d code initial .request) := by
  obtain ⟨h,selected,seq,closed,hit,value⟩ := w
  have foundIndex := peer_present hit
  have bound := ((NodeFind.reference_is_first _ _ _).mp foundIndex).1
  have dataEq : (ramView p s).read64 ((member l (peerOf i))+112#64) = (i.stored (peerOf i)) :=
    (closed.searchable o.before selected.hit).sequence _ bound
  have raw : mappedBytes (view p s) ((member l (peerOf i))+112#64) 8 = (i.stored (peerOf i)) := by
    rw [← view_word]
    exact dataEq
  obtain ⟨pathA,keptA⟩ := selectPeer_run guard h.pc value read raw
  have stepA := travel_selectPeer base (member l (peerOf i)) (i.stored (peerOf i)) s
  have pinsA := stepA.pins h (advance_pc _ _ _ _)
  have guardA := Guard.follow guard keptA stepA.mem
  have readVal : (selectPeerState base (member l (peerOf i)) (i.stored (peerOf i)) s).regs.get? .x5 = some (i.stored (peerOf i)) := by unfold selectPeerState; exact advance_here _ _ _ _ (by decide)
  have seqVal : (selectPeerState base (member l (peerOf i)) (i.stored (peerOf i)) s).regs.get? .x18 = some (sequenceOf i) := by simp (disch := decide) only [selectPeerState,advanceData,read_put_other]; exact seq
  obtain ⟨path,_⟩ := stale_run guardA pinsA.pc readVal seqVal
  have step := stepA.trans (travel_stale base (i.stored (peerOf i)) (sequenceOf i) (selectPeerState base (member l (peerOf i)) (i.stored (peerOf i)) s))
  have pins := step.pins h (branch_pc _ _)
  have branch : ¬ ((sequenceOf i).toNat ≤ (i.stored (peerOf i)).toNat) := Nat.not_le.mpr ok
  have pick : staleNext (i.stored (peerOf i)) (sequenceOf i) = 93 := by simp [staleNext,branch]
  rw [pick] at pins
  apply local_step (pathA.append path) (by intro e; cases e)
  exact ⟨pins,selected,
    by rw [step.data p]; exact closed,
    by rw [refresh_if hit,if_pos ok],
    by simp (disch := decide) only [staleState,branchState,selectPeerState,advanceData,read_put_other,read_put]⟩

theorem stale_rule (o : Start p base l i d code initial)
    (bad : ¬ ((i.stored (peerOf i)).toNat < (sequenceOf i).toNat))
    (w : Inv p base l i d code initial .compare s) (guard : Guard p base initial s)
    (read : ∀ t, Kept s t → t.mem = s.mem → WordRead p t ((member l (peerOf i))+112#64)) :
    Total (Step c) (Audit c) (.body .compare) s (Inv p base l i d code initial .leave) := by
  obtain ⟨h,selected,seq,closed,hit,value⟩ := w
  have foundIndex := peer_present hit
  have bound := ((NodeFind.reference_is_first _ _ _).mp foundIndex).1
  have dataEq : (ramView p s).read64 ((member l (peerOf i))+112#64) = (i.stored (peerOf i)) :=
    (closed.searchable o.before selected.hit).sequence _ bound
  have raw : mappedBytes (view p s) ((member l (peerOf i))+112#64) 8 = (i.stored (peerOf i)) := by
    rw [← view_word]
    exact dataEq
  obtain ⟨pathA,keptA⟩ := selectPeer_run guard h.pc value read raw
  have stepA := travel_selectPeer base (member l (peerOf i)) (i.stored (peerOf i)) s
  have pinsA := stepA.pins h (advance_pc _ _ _ _)
  have guardA := Guard.follow guard keptA stepA.mem
  have readVal : (selectPeerState base (member l (peerOf i)) (i.stored (peerOf i)) s).regs.get? .x5 = some (i.stored (peerOf i)) := by unfold selectPeerState; exact advance_here _ _ _ _ (by decide)
  have seqVal : (selectPeerState base (member l (peerOf i)) (i.stored (peerOf i)) s).regs.get? .x18 = some (sequenceOf i) := by simp (disch := decide) only [selectPeerState,advanceData,read_put_other]; exact seq
  obtain ⟨path,_⟩ := stale_run guardA pinsA.pc readVal seqVal
  have step := stepA.trans (travel_stale base (i.stored (peerOf i)) (sequenceOf i) (selectPeerState base (member l (peerOf i)) (i.stored (peerOf i)) s))
  have pins := step.pins h (branch_pc _ _)
  have branch : (sequenceOf i).toNat ≤ (i.stored (peerOf i)).toNat := Nat.le_of_not_gt bad
  have pick : staleNext (i.stored (peerOf i)) (sequenceOf i) = 99 := by simp [staleNext,branch]
  rw [pick] at pins
  apply local_step (pathA.append path) (by intro e; cases e)
  exact ⟨pins,finished selected (by rw [refresh_if hit,if_neg bad]) (by rw [step.data p]; exact closed)⟩

end Discv5.OnPong.RISCV64
