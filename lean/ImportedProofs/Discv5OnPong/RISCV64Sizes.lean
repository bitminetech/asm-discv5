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

theorem four_rule (o : Start p base l i d code initial)
    (ok : octets i = 4)
    (w : Inv p base l i d code initial .four s) (guard : Guard p base initial s)
    (read : ∀ t, Kept s t → t.mem = s.mem → WordRead p t ((ipRoot l i.query)+16#64)) :
    Total (Step c) (Audit c) (.body .four) s (Inv p base l i d code initial .portField) := by
  obtain ⟨h,clean,selected,seq,req,live,bytes,ptr⟩ := w
  have data := o.before.keep clean
  have widthEq := data.decoded.ip_width live bytes
  have dataEq : (ramView p s).read64 ((ipRoot l i.query)+16#64) = (BitVec.ofNat 64 (octets i)) := by
    rw [← widthEq,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    rfl
  have raw : mappedBytes (view p s) ((ipRoot l i.query)+16#64) 8 = (BitVec.ofNat 64 (octets i)) := by
    rw [← view_word]
    exact dataEq
  obtain ⟨pathA,keptA⟩ := readSizeIP_run guard h.pc ptr read raw
  have stepA := travel_readSizeIP base (BitVec.ofNat 64 (octets i)) s
  have pinsA := stepA.pins h (advance_pc _ _ _ _)
  have guardA := Guard.follow guard keptA stepA.mem
  have readVal : (readSizeIPState base (BitVec.ofNat 64 (octets i)) s).regs.get? .x22 = some (BitVec.ofNat 64 (octets i)) := by unfold readSizeIPState; exact advance_here _ _ _ _ (by decide)
  obtain ⟨path,_⟩ := ipv4_run guardA pinsA.pc readVal
  have step := stepA.trans (travel_ipv4 base (BitVec.ofNat 64 (octets i)) (readSizeIPState base (BitVec.ofNat 64 (octets i)) s))
  have pins := step.pins h (branch_pc _ _)
  have branch : (BitVec.ofNat 64 (octets i)) = 4#64 := by
    rw [ok]
  have pick : ipv4Target (BitVec.ofNat 64 (octets i)) = 48 := by simp [ipv4Target,ipv4Jump,branch]
  rw [pick] at pins
  apply local_step (pathA.append path) (by intro e; cases e)
  exact ⟨pins,by rw [step.data p]; exact clean,
    selected,
    by simp (disch := decide) only [ipv4State,branchState,readSizeIPState,advanceData,read_put_other]; exact seq,
    by simp (disch := decide) only [ipv4State,branchState,readSizeIPState,advanceData,read_put_other]; exact req,
    ⟨bytes,.inl ok⟩,
    by simp (disch := decide) only [ipv4State,branchState,readSizeIPState,advanceData,read_put_other]; exact ptr,
    by simp (disch := decide) only [ipv4State,branchState,readSizeIPState,advanceData,read_put_other,read_put]⟩

theorem notFour_rule (o : Start p base l i d code initial)
    (bad : ¬ (octets i = 4))
    (w : Inv p base l i d code initial .four s) (guard : Guard p base initial s)
    (read : ∀ t, Kept s t → t.mem = s.mem → WordRead p t ((ipRoot l i.query)+16#64)) :
    Total (Step c) (Audit c) (.body .four) s (Inv p base l i d code initial .sixteen) := by
  obtain ⟨h,clean,selected,seq,req,live,bytes,ptr⟩ := w
  have data := o.before.keep clean
  have widthEq := data.decoded.ip_width live bytes
  have dataEq : (ramView p s).read64 ((ipRoot l i.query)+16#64) = (BitVec.ofNat 64 (octets i)) := by
    rw [← widthEq,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    rfl
  have raw : mappedBytes (view p s) ((ipRoot l i.query)+16#64) 8 = (BitVec.ofNat 64 (octets i)) := by
    rw [← view_word]
    exact dataEq
  obtain ⟨pathA,keptA⟩ := readSizeIP_run guard h.pc ptr read raw
  have stepA := travel_readSizeIP base (BitVec.ofNat 64 (octets i)) s
  have pinsA := stepA.pins h (advance_pc _ _ _ _)
  have guardA := Guard.follow guard keptA stepA.mem
  have readVal : (readSizeIPState base (BitVec.ofNat 64 (octets i)) s).regs.get? .x22 = some (BitVec.ofNat 64 (octets i)) := by unfold readSizeIPState; exact advance_here _ _ _ _ (by decide)
  obtain ⟨path,_⟩ := ipv4_run guardA pinsA.pc readVal
  have step := stepA.trans (travel_ipv4 base (BitVec.ofNat 64 (octets i)) (readSizeIPState base (BitVec.ofNat 64 (octets i)) s))
  have pins := step.pins h (branch_pc _ _)
  have branch : (BitVec.ofNat 64 (octets i)) ≠ 4#64 := by
    intro h
    apply bad
    exact widthEq.symm.trans (congrArg BitVec.toNat (dataEq.trans h))
  have pick : ipv4Target (BitVec.ofNat 64 (octets i)) = 46 := by simp [ipv4Target,ipv4Jump,branch]
  rw [pick] at pins
  apply local_step (pathA.append path) (by intro e; cases e)
  exact ⟨pins,by rw [step.data p]; exact clean,
    selected,
    by simp (disch := decide) only [ipv4State,branchState,readSizeIPState,advanceData,read_put_other]; exact seq,
    by simp (disch := decide) only [ipv4State,branchState,readSizeIPState,advanceData,read_put_other]; exact req,
    live,
    bytes,
    by simp (disch := decide) only [ipv4State,branchState,readSizeIPState,advanceData,read_put_other]; exact ptr,
    by simp (disch := decide) only [ipv4State,branchState,readSizeIPState,advanceData,read_put_other,read_put],
    bad⟩

theorem sixteen_rule (o : Start p base l i d code initial)
    (ok : octets i = 16)
    (w : Inv p base l i d code initial .sixteen s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .sixteen) s (Inv p base l i d code initial .portField) := by
  obtain ⟨h,clean,selected,seq,req,live,bytes,ptr,size,notFour⟩ := w
  have data := o.before.keep clean
  have widthEq := data.decoded.ip_width live bytes
  have dataEq : (ramView p s).read64 ((ipRoot l i.query)+16#64) = (BitVec.ofNat 64 (octets i)) := by
    rw [← widthEq,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    rfl
  obtain ⟨path,_⟩ := ipv6_run guard h.pc size
  have step := travel_ipv6 base (BitVec.ofNat 64 (octets i)) s
  have pins := step.pins h (branch_pc _ _)
  have branch : (BitVec.ofNat 64 (octets i)) = 16#64 := by
    rw [ok]
  have pick : ipv6Target (BitVec.ofNat 64 (octets i)) = 48 := by simp [ipv6Target,ipv6Jump,branch]
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  exact ⟨pins,by rw [step.data p]; exact clean,
    selected,
    by simp (disch := decide) only [ipv6State,branchState,advanceData,read_put_other]; exact seq,
    by simp (disch := decide) only [ipv6State,branchState,advanceData,read_put_other]; exact req,
    ⟨bytes,.inr ok⟩,
    by simp (disch := decide) only [ipv6State,branchState,advanceData,read_put_other]; exact ptr,
    by simp (disch := decide) only [ipv6State,branchState,advanceData,read_put_other]; exact size⟩

theorem wrongWidth_rule (o : Start p base l i d code initial)
    (bad : ¬ (octets i = 16))
    (w : Inv p base l i d code initial .sixteen s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .sixteen) s (Inv p base l i d code initial .retire) := by
  obtain ⟨h,clean,selected,seq,req,live,bytes,ptr,size,notFour⟩ := w
  have data := o.before.keep clean
  have widthEq := data.decoded.ip_width live bytes
  have dataEq : (ramView p s).read64 ((ipRoot l i.query)+16#64) = (BitVec.ofNat 64 (octets i)) := by
    rw [← widthEq,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    rfl
  obtain ⟨path,_⟩ := ipv6_run guard h.pc size
  have step := travel_ipv6 base (BitVec.ofNat 64 (octets i)) s
  have pins := step.pins h (branch_pc _ _)
  have branch : (BitVec.ofNat 64 (octets i)) ≠ 16#64 := by
    intro h
    apply bad
    exact widthEq.symm.trans (congrArg BitVec.toNat (dataEq.trans h))
  have pick : ipv6Target (BitVec.ofNat 64 (octets i)) = 82 := by simp [ipv6Target,ipv6Jump,branch]
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  have v4 : width (ramView p s) (ipRoot l i.query) ≠ 4#64 :=
    fun e => notFour (widthEq.symm.trans (congrArg BitVec.toNat e))
  have miss := data.decoded.bad_width live ((data.decoded.ip_kind live).mpr bytes) v4
    (fun e => bad (widthEq.symm.trans (congrArg BitVec.toNat e)))
  exact ⟨pins,selected,
    by simp (disch := decide) only [ipv6State,branchState,advanceData,read_put_other]; exact seq,
    by simp (disch := decide) only [ipv6State,branchState,advanceData,read_put_other]; exact req,
    skipped_ip miss (by rw [step.data p]; exact clean)⟩

end Discv5.OnPong.RISCV64
