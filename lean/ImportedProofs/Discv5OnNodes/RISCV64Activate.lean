import ImportedProofs.Discv5OnNodes.Target
import ImportedProofs.Discv5OnNodes.RISCV64Begin

noncomputable section
namespace Discv5.OnNodes.RISCV64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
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

open OnAddNode.RISCV64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : ENRDecode.RISCV64.LinkedImage} {x : Item}

variable {c : Driver p base l i d code initial}

open LookupAdvance (lookupArea)

theorem activate_rule (o : Start p base l i d code initial)
    (w : Inv p base l i d code initial .activate s) (guard : Guard p base initial s)
    (indexRead : ∀ t, Kept s t → t.mem = s.mem → ByteRead p t (requestPtr l i+127#64))
    (stateRead : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (l.scratch.base+8#64))
    (flagRead : ∀ t, Kept s t → t.mem = s.mem → WordRead p t
      ((lookupArea l (rowIndex i)).base+32#64)) :
    Total (Step c) (Audit c) (.body .activate) s (Inv p base l i d code initial .prepare) := by
  obtain ⟨h,clean,sel,count,root,req,tag,zero⟩ := w
  have data := o.before.keep clean
  have state := data.data.state
  have active := chosen_active sel data.routing tag
  have target := active_addr sel data.routing tag
  rw [view_word] at state active
  let j := rowIndex i
  let a := whichState base (num j.val) s
  let b := scaled base j a
  let t := getStateState base l.state b
  let u := lookupBaseState base l.state (slotOffset j) t
  let v := activeLookupState base (activeFlag i) u
  let f := inactiveState base (activeFlag i) v
  have val : (mappedBytes (view p s) (requestPtr l i + 127#64) 1).zeroExtend 64 = num j.val :=
    chosen_index sel data.routing tag
  obtain ⟨pa,ka⟩ := which_run guard h.pc req indexRead val
  have ta := travel_which base (num j.val) s
  have ha := ta.pins h (advance_pc _ _ _ _)
  have scale : a.regs.get? .x5 = some (num j.val) := by
    unfold a whichState; exact advance_here _ _ _ _ (by decide)
  obtain ⟨pb,kb⟩ := scale_run (j := j) (guard.follow ka ta.mem) ha.pc scale
  have tb := ta.trans (travel_scaled base j a)
  have hb := tb.pins h (advance_pc _ _ _ _)
  have keep := ka.trans kb
  obtain ⟨pt,kt⟩ := getState_run (guard.follow keep tb.mem) hb.pc hb.work
    (fun m k eq => stateRead m (keep.trans k) (eq.trans tb.mem)) state
  have tt := tb.trans (travel_getState base l.state b)
  have ht := tt.pins h (advance_pc _ _ _ _)
  have addr : t.regs.get? .x6 = some l.state := by
    unfold t getStateState; exact advance_here _ _ _ _ (by decide)
  have idx : t.regs.get? .x5 = some (slotOffset j) := by
    simp (disch := decide) only [t,b,getStateState,scaled,advanceData,read_put_other,read_put]
  obtain ⟨pu,ku⟩ := lookupBase_run (guard.follow (keep.trans kt) tt.mem) ht.pc addr idx
  have tu := tt.trans (travel_lookupBase base l.state (slotOffset j) t)
  have hu := tu.pins h (advance_pc _ _ _ _)
  have ptr : u.regs.get? .x5 = some (lookupArea l j).base := by
    simp (disch := decide) only [u,lookupBaseState,advanceData,read_put_other,read_put]
    rw [BitVec.add_comm,address_sum]
    rfl
  have kept := (keep.trans kt).trans ku
  obtain ⟨pv,kv⟩ := activeLookup_run (guard.follow kept tu.mem) hu.pc ptr
    (fun m k eq => flagRead m (kept.trans k) (eq.trans tu.mem)) active
  have tv := tu.trans (travel_activeLookup base (activeFlag i) u)
  have hv := tv.pins h (advance_pc _ _ _ _)
  have word : v.regs.get? .x6 = some (activeFlag i) := by
    unfold v activeLookupState; exact advance_here _ _ _ _ (by decide)
  obtain ⟨pf,kf⟩ := inactive_run (guard.follow (kept.trans kv) tv.mem) hv.pc word
  have tf := tv.trans (travel_inactive base (activeFlag i) v)
  have hf := tf.pins h (branch_pc _ _)
  have path := ((((pa.append pb).append pt).append pu).append pv).append pf
  have regs (r : Register) (nr : r ≠ .x5) (nr6 : r ≠ .x6)
      (n17 : r ≠ .x17) (pc : r ≠ .PC) (next : r ≠ .nextPC) :
      f.regs.get? r = s.regs.get? r := by
    simp only [f,v,u,t,b,a,inactiveState,activeLookupState,lookupBaseState,getStateState,
      scaled,whichState,branchState,advanceData,read_put_other _ _ _ _ nr,
      read_put_other _ _ _ _ nr6,read_put_other _ _ _ _ n17,read_put_other _ _ _ _ pc,
      read_put_other _ _ _ _ next]
  have keep23 := (regs .x23 (by decide) (by decide) (by decide) (by decide) (by decide)).trans count
  have keep22 := (regs .x22 (by decide) (by decide) (by decide) (by decide) (by decide)).trans root
  have keep9 := (regs .x9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans req
  by_cases off : activeFlag i = 0
  · have pick : inactiveTarget (activeFlag i) = 58 := by rw [off]; rfl
    rw [pick] at hf
    have path' : BodyReplay base (link initial) s (localTrace base initial l i .activate) f := by
      simp only [localTrace,show i.active (chosen i).index.toNat = 0 from off,if_true,List.append_nil]
      exact path
    apply local_step path' (by intro e; cases e)
    refine ⟨hf,clean,sel,keep23,keep22,keep9,?_⟩
    rw [target,if_pos off]
    exact (regs .x21 (by decide) (by decide) (by decide) (by decide) (by decide)).trans zero
  · have pick : inactiveTarget (activeFlag i) = 57 := by simp [inactiveTarget]; exact off
    rw [pick] at hf
    have old : f.regs.get? .x5 = some (lookupArea l j).base := by
      simp (disch := decide) only [f,v,inactiveState,activeLookupState,branchState,advanceData,read_put_other]
      exact ptr
    obtain ⟨pg,_⟩ := keepLookup_run (guard.follow ((kept.trans kv).trans kf) tf.mem) hf.pc old
    have pins := (travel_keepLookup base (lookupArea l j).base f).pins hf (advance_pc _ _ _ _)
    have path' : BodyReplay base (link initial) s (localTrace base initial l i .activate)
        (keepLookupState base (lookupArea l j).base f) := by
      simp only [localTrace,if_neg (show i.active (chosen i).index.toNat ≠ 0 from off)]
      exact path.append pg
    apply local_step path' (by intro e; cases e)
    refine ⟨pins,clean,sel,?_,?_,?_,?_⟩
    · rw [keepLookupState,advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]; exact keep23
    · rw [keepLookupState,advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]; exact keep22
    · rw [keepLookupState,advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]; exact keep9
    · rw [target,if_neg off]
      unfold keepLookupState; exact advance_here _ _ _ _ (by decide)

end Discv5.OnNodes.RISCV64
