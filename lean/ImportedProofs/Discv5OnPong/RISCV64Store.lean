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

theorem action_aligned (v : l.Valid d) (room : 80 ≤ d.capacity-24-d.used)
    (fit : j+8 ≤ 80) (aligned : j%8 = 0) : (baseAt l d j).toNat % 8 = 0 := by
  have extent := v.queue
  have slot := SendMessage.offset_aligned v.actions (by omega : 24+d.used+80 ≤ l.actions.bytes)
    (by decide) (by have := v.aligned.2; omega)
  exact (SendMessage.offset_aligned slot fit (by decide) aligned).2

theorem stored_other (p : Placement) (base : Address) (k : SiteIndex) (s : Machine)
    (addr word : Address) (reg : Register) (ne : reg ≠ .PC) (diff : reg ≠ .nextPC) :
    (storedWord p base k s addr word).regs.get? reg = s.regs.get? reg := by
  rw [storedWord,read_put_other _ _ _ _ ne]
  change (put s .nextPC (fallPC base k)).regs.get? reg = _
  exact read_put_other _ _ _ _ diff

theorem writePort_rule (o : Start p base l i d code initial)
    (w : Inv p base l i d code initial .writePort s) (guard : Guard p base initial s)
    (mapping : Contiguous p (baseAt l d 16))
    (write : ∀ t, Kept s t → t.mem = s.mem → Discv5.Bucket.RISCV64.OrdinaryWordWrite
      (put t .nextPC (fallPC base 64)) (baseAt l d 16) (p.physical (baseAt l d 16))) :
    Total (Step c) (Audit c) (.body .writePort) s (Inv p base l i d code initial .version) := by
  obtain ⟨h,selected,seq,req,loc,len,ptr,size,port,slotReg,res⟩ := w
  have area : SendMessage.Within (Crypto.Baseline.Region.mk (baseAt l d 16) 8) l.actions :=
    piece_in o.before.valid res.changed.room (by decide : 16+8 ≤ 80) (by decide)
  have align := action_aligned o.before.valid res.changed.room (by decide : 16+8 ≤ 80) (by decide)
  obtain ⟨pathA,kept⟩ := takeAction_run guard h.pc slotReg
  have step := travel_takeAction base (slot l d).base s
  have pin := step.pins h (advance_pc _ _ _ _)
  have dst : (takeActionState base (slot l d).base s).regs.get? .x20 = some (slot l d).base := by
    unfold takeActionState
    exact advance_here _ _ _ _ (by decide)
  have word : (takeActionState base (slot l d).base s).regs.get? .x23 = some (portOf i) := by
    rw [takeActionState,advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact port
  have pathB := portWrite_run (Guard.follow guard kept step.mem) pin.pc dst word (write _ kept step.mem) align
  obtain ⟨patch,pins⟩ := edit o (portOf i) 64 area mapping pin
  rw [show fallPC base 64 = sitePC base 65 from pc_add base 64 65 _ rfl] at pins
  apply local_step (pathA.append pathB) (by intro e; cases e)
  exact ⟨pins,selected,by simp (disch := decide) only [portWriteState,stored_other,takeActionState,advanceData,read_put_other]; exact seq,
    by simp (disch := decide) only [portWriteState,stored_other,takeActionState,advanceData,read_put_other]; exact req,loc,len,
    by simp (disch := decide) only [portWriteState,stored_other,takeActionState,advanceData,read_put_other]; exact ptr,
    by simp (disch := decide) only [portWriteState,stored_other,takeActionState,advanceData,read_put_other]; exact size,
    by rw [portWriteState,stored_other _ _ _ _ _ _ _ (by decide) (by decide)]; exact dst,
    (ramView p s),res,patch⟩

end Discv5.OnPong.RISCV64
