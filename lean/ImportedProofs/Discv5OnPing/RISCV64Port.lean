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

theorem Writing.port (o : Start p base l i r code initial) (w : Writing p base l r code initial 34 (tail r) s)
    (m : ScalarMapping p (portCall base r.portWord s) (childPC base .scalar) code)
    (g0 : ∀ u, Kept s u → u.mem = s.mem → Ready p u base (link initial))
    (g1 : ∀ u, Kept s u → u.mem = s.mem → WordRead p u (sender l+0#64)) :
    BodyReplay base (link initial) s (portEvents base (sender l)) (portCall base r.portWord s) ∧
    Prepared p base l r code initial 36 (tail r) (portCall base r.portWord s) ∧
    ScalarArgs l (tail r) r.portWord (portCall base r.portWord s) ∧
    RLPUInt.RISCV64.Entry (scalarLayout p) (portCall base r.portWord s) (childPC base .scalar) := by
  have d0 : mappedBytes (view p s) (sender l+0#64) 8 = r.portWord := by
    rw [← view_word,BitVec.add_zero]
    exact (w.source o).port
  have path := port_call g0 w.pc w.endpoint g1 d0 (o.aligned .scalar)
  have x1 : (portCall base r.portWord s).regs.get? .x1 = some (sitePC base 36) := by
    unfold portCall called
    all_goals unfold advanceData
    all_goals repeat rw [read_put_other _ _ _ _ (by decide)]
    all_goals rw [read_put]
  have x2 : (portCall base r.portWord s).regs.get? .x2 = some (level l) := by
    unfold portCall called
    all_goals unfold advanceData
    all_goals repeat rw [read_put_other _ _ _ _ (by decide)]
    all_goals exact w.sp
  have x3 : (portCall base r.portWord s).regs.get? .x3 = s.regs.get? .x3 := by
    unfold portCall called
    all_goals unfold advanceData
    all_goals repeat rw [read_put_other _ _ _ _ (by decide)]
  have x4 : (portCall base r.portWord s).regs.get? .x4 = s.regs.get? .x4 := by
    unfold portCall called
    all_goals unfold advanceData
    all_goals repeat rw [read_put_other _ _ _ _ (by decide)]
  have x18 : (portCall base r.portWord s).regs.get? .x18 = some (sender l) := by
    unfold portCall called
    all_goals unfold advanceData
    all_goals repeat rw [read_put_other _ _ _ _ (by decide)]
    all_goals exact w.endpoint
  have x26 : (portCall base r.portWord s).regs.get? .x26 = some l.scratch.base := by
    unfold portCall called
    all_goals unfold advanceData
    all_goals repeat rw [read_put_other _ _ _ _ (by decide)]
    all_goals exact w.work
  have x10 : (portCall base r.portWord s).regs.get? .x10 = some (atField l (tail r).length) := by
    unfold portCall called
    all_goals unfold advanceData
    all_goals repeat rw [read_put_other _ _ _ _ (by decide)]
    all_goals exact w.ptr
  have x11 : (portCall base r.portWord s).regs.get? .x11 = some r.portWord := by
    unfold portCall called
    all_goals unfold advanceData
    all_goals repeat rw [read_put_other _ _ _ _ (by decide)]
    all_goals rw [read_put]
  have arg : ScalarArgs l (tail r) r.portWord (portCall base r.portWord s) := by
    refine ⟨⟨o.arch,?_,?_⟩,?_,?_,?_,?_,?_⟩
    · unfold stackPointer; rw [x2]; rfl
    · unfold stackPointer; rw [x2]; rfl
    · rw [RLPUInt.RISCV64.pointer,x10]; rfl
    · rw [RLPUInt.RISCV64.inputValue,x11]; rfl
    · rw [RLPUInt.RISCV64.pointer,x10]; rfl
    · rw [RLPUInt.RISCV64.inputValue,x11]; rfl
    · rw [RLPUInt.RISCV64.link,x1]; rfl
  have fixed : fixedRegs (portCall base r.portWord s) = fixedRegs s := Prod.ext x3 x4
  have saved : Carried (portCall base r.portWord s) := by
    apply w.carried.transfer
    intro u hu
    obtain ⟨pc,ra,np,tmp,a0,a1,a2,a7⟩ := hu
    unfold portCall called
    all_goals
      repeat first
        | rw [read_put_other _ _ _ _ pc]
        | rw [read_put_other _ _ _ _ ra]
        | rw [read_put_other _ _ _ _ np]
        | rw [advance_other _ _ _ _ _ pc a1 np]
  exact ⟨path.1,⟨x1,x26,x18,fixed.trans w.fixed,w.frame,w.stored,saved⟩,arg,
    scalar_entry o.space arg (slice o.space (space_port r)) m (read_put _ _ _)⟩

end Discv5.OnPing.RISCV64
