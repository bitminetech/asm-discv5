import ImportedProofs.Discv5OnPong.RISCV64Protocol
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

theorem payload_rule (_o : Start p base l i d code initial)
    (w : Inv p base l i d code initial .payload s) (guard : Guard p base initial s)
    (read : ∀ t, Kept s t → t.mem = s.mem → WordRead p t ((ipRoot l i.query)+8#64)) :
    Total (Step c) (Audit c) (.body .payload) s (Inv p base l i d code initial .copyIP) := by
  obtain ⟨h,selected,seq,req,loc,len,ptr,size,slotReg,addressed,empty⟩ := w
  let word := OnPong.start (ramView p s) (ipRoot l i.query)
  obtain ⟨one,k1⟩ := ipStart_run guard h.pc slotReg
  have a := travel_ipStart base (slot l d).base s
  have pc := (a.pins h (advance_pc _ _ _ _)).pc
  let u := ipStartState base (slot l d).base s
  have held : u.regs.get? .x21 = some (ipRoot l i.query) := by
    simp (disch := decide) only [u,ipStartState,advanceData,read_put_other]
    exact ptr
  have raw : mappedBytes (view p u) ((ipRoot l i.query)+8#64) 8 = word := by
    rw [← view_word]
    exact rfl
  obtain ⟨two,k2⟩ := readOffset_run (Guard.follow guard k1 a.mem) pc held
    (fun t k same => read t (k1.trans k) (same.trans a.mem)) raw
  have b := a.trans (travel_readOffset base word u)
  let v := readOffsetState base word u
  have v11 : v.regs.get? .x11 = some word := by
    unfold v readOffsetState
    exact advance_here _ _ _ _ (by decide)
  obtain ⟨three,_⟩ := ipOrigin_run (Guard.follow guard (k1.trans k2) b.mem)
    (b.pins h (advance_pc _ _ _ _)).pc v11 (b.work.trans h.work)
  have step := b.trans (travel_ipOrigin base word l.scratch.base v)
  have pins := step.pins h (advance_pc _ _ _ _)
  apply local_step ((one.append two).append three) (by intro e; cases e)
  refine ⟨pins,selected,?_,?_,loc,len,?_,?_,?_,by rw [step.data p]; exact addressed,
    by rw [step.data p]; exact empty,?_,?_⟩
  all_goals simp (disch := decide) only [ipOriginState,readOffsetState,ipStartState,
    advanceData,read_put_other]
  · exact seq
  · exact req
  · exact ptr
  · exact size
  · exact slotReg
  · rw [read_put]
    rfl
  · rw [read_put]
    apply congrArg some
    change word + 9408 + l.scratch.base = l.scratch.base + 9408#64 + word
    rw [BitVec.add_comm _ l.scratch.base,BitVec.add_comm word,BitVec.add_assoc]
    rfl

end Discv5.OnPong.RISCV64
