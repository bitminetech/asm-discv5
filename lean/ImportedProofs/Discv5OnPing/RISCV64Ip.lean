import ImportedProofs.Discv5OnPing.RISCV64Result

noncomputable section

namespace Discv5.OnPing.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

open PacketEncode.RISCV64 (fixedRegs)

theorem Writing.bytes (o : Start p base l i r code initial) (w : Writing p base l r code initial 27 (mid r) s)
    (m : BytesMapping p (bytesCall base (sender l) r.family s) (childPC base .bytes) code)
    (g0 : ∀ u, Kept s u → u.mem = s.mem → Ready p u base (link initial))
    (g1 : ∀ u, Kept s u → u.mem = s.mem → WordRead p u (sender l+8#64)) :
    BodyReplay base (link initial) s (bytesEvents base (sender l) r.family) (bytesCall base (sender l) r.family s) ∧
    Prepared p base l r code initial 34 (mid r) (bytesCall base (sender l) r.family s) ∧
    BytesArgs p l r (bytesCall base (sender l) r.family s) ∧
    RLPBytes.RISCV64.Entry (ReqidOut.RISCV64.layout p) (bytesCall base (sender l) r.family s) (childPC base .bytes) := by
  have d0 : mappedBytes (view p s) (sender l+8#64) 8 = r.family := by
    rw [← view_word]
    exact (w.source o).family
  have path := bytes_call g0 w.pc w.endpoint g1 d0 (o.aligned .bytes)
  have eq : (bytesCall base (sender l) r.family s).mem = s.mem := by
    unfold bytesCall chooseAddress
    split <;> rfl
  have same := memory_frame (p := p) (l := l) (code := code) eq
  have frame := w.frame.trans same.partial
  have stored := same.stored o.space (Nat.le_trans (Nat.le_add_right _ _) (space_ip r)) w.stored
  have x1 : (bytesCall base (sender l) r.family s).regs.get? .x1 = some (sitePC base 34) := by
    unfold bytesCall chooseAddress called
    by_cases is4 : r.family = 4#64
    all_goals simp only [is4, if_true, if_false]
    all_goals unfold branchState
    all_goals unfold advanceData
    all_goals repeat rw [read_put_other _ _ _ _ (by decide)]
    all_goals rw [read_put]
  have x2 : (bytesCall base (sender l) r.family s).regs.get? .x2 = some (level l) := by
    unfold bytesCall chooseAddress called
    by_cases is4 : r.family = 4#64
    all_goals simp only [is4, if_true, if_false]
    all_goals unfold branchState
    all_goals unfold advanceData
    all_goals repeat rw [read_put_other _ _ _ _ (by decide)]
    all_goals exact w.sp
  have x3 : (bytesCall base (sender l) r.family s).regs.get? .x3 = s.regs.get? .x3 := by
    unfold bytesCall chooseAddress called
    by_cases is4 : r.family = 4#64
    all_goals simp only [is4, if_true, if_false]
    all_goals unfold branchState
    all_goals unfold advanceData
    all_goals repeat rw [read_put_other _ _ _ _ (by decide)]
  have x4 : (bytesCall base (sender l) r.family s).regs.get? .x4 = s.regs.get? .x4 := by
    unfold bytesCall chooseAddress called
    by_cases is4 : r.family = 4#64
    all_goals simp only [is4, if_true, if_false]
    all_goals unfold branchState
    all_goals unfold advanceData
    all_goals repeat rw [read_put_other _ _ _ _ (by decide)]
  have x18 : (bytesCall base (sender l) r.family s).regs.get? .x18 = some (sender l) := by
    unfold bytesCall chooseAddress called
    by_cases is4 : r.family = 4#64
    all_goals simp only [is4, if_true, if_false]
    all_goals unfold branchState
    all_goals unfold advanceData
    all_goals repeat rw [read_put_other _ _ _ _ (by decide)]
    all_goals exact w.endpoint
  have x26 : (bytesCall base (sender l) r.family s).regs.get? .x26 = some l.scratch.base := by
    unfold bytesCall chooseAddress called
    by_cases is4 : r.family = 4#64
    all_goals simp only [is4, if_true, if_false]
    all_goals unfold branchState
    all_goals unfold advanceData
    all_goals repeat rw [read_put_other _ _ _ _ (by decide)]
    all_goals exact w.work
  have x10 : (bytesCall base (sender l) r.family s).regs.get? .x10 = some (atField l (mid r).length) := by
    unfold bytesCall chooseAddress called
    by_cases is4 : r.family = 4#64
    all_goals simp only [is4, if_true, if_false]
    all_goals unfold branchState
    all_goals unfold advanceData
    all_goals repeat rw [read_put_other _ _ _ _ (by decide)]
    all_goals exact w.ptr
  have x11 : (bytesCall base (sender l) r.family s).regs.get? .x11 = some (sender l+16) := by
    unfold bytesCall chooseAddress called
    by_cases is4 : r.family = 4#64
    all_goals simp only [is4, if_true, if_false]
    all_goals unfold branchState
    all_goals unfold advanceData
    all_goals repeat rw [read_put_other _ _ _ _ (by decide)]
    all_goals rw [read_put]
  have x12 : (bytesCall base (sender l) r.family s).regs.get? .x12 = some (addressSize r.family) := by
    unfold bytesCall chooseAddress called
    by_cases is4 : r.family = 4#64
    all_goals simp only [addressSize, is4, if_true, if_false]
    all_goals unfold branchState
    all_goals unfold advanceData
    all_goals repeat rw [read_put_other _ _ _ _ (by decide)]
    all_goals rw [read_put]
  have arg : BytesArgs p l r (bytesCall base (sender l) r.family s) := by
    refine ⟨⟨o.arch,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · unfold stackPointer; rw [x2]; rfl
    · unfold stackPointer; rw [x2]; rfl
    · rw [RLPBytes.RISCV64.pointer,x10]; rfl
    · rw [RLPBytes.RISCV64.source,x11]; rfl
    · rw [RLPBytes.RISCV64.inputValue,x12]
      change (addressSize r.family).toNat = _
      rw [address_length,addressSize]
      change (if r.family = 4#64 then (4#64) else (16#64)).toNat = _
      split <;> rfl
    · exact o.source.keep (stable o.space o.save frame)
    · rw [RLPBytes.RISCV64.pointer,x10]; rfl
    · rw [RLPBytes.RISCV64.source,x11]; rfl
    · rw [RLPBytes.RISCV64.inputValue,x12]; rfl
    · rw [RLPBytes.RISCV64.link,x1]; rfl
  have fixed : fixedRegs (bytesCall base (sender l) r.family s) = fixedRegs s := Prod.ext x3 x4
  have saved : Carried (bytesCall base (sender l) r.family s) := by
    apply w.carried.transfer
    intro u hu
    obtain ⟨pc,ra,np,tmp,a0,a1,a2,a7⟩ := hu
    unfold bytesCall called chooseAddress
    split <;> unfold branchState
    all_goals
      repeat first
        | rw [read_put_other _ _ _ _ pc]
        | rw [read_put_other _ _ _ _ ra]
        | rw [read_put_other _ _ _ _ np]
        | rw [advance_other _ _ _ _ _ pc tmp np]
        | rw [advance_other _ _ _ _ _ pc a1 np]
        | rw [advance_other _ _ _ _ _ pc a2 np]
        | rw [advance_other _ _ _ _ _ pc a7 np]
  exact ⟨path.1,⟨x1,x26,x18,fixed.trans w.fixed,frame,stored,saved⟩,arg,
    bytes_entry o.space arg (slice o.space (space_ip r)) m (read_put _ _ _)⟩

end Discv5.OnPing.RISCV64
