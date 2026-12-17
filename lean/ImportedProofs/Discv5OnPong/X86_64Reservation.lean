import ImportedProofs.Discv5OnPong.X86_64ArgsB
namespace Discv5.OnPong.X86_64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

variable {c : Driver l i d code initial}

theorem spill_area (o : Start l i d code initial) : SendMessage.Within (spill l) (own l) := by
  have size : 8 ≤ (own l).bytes := by unfold own; rw [o.arch]; exact (by decide : 8 ≤ 80)
  exact ⟨Nat.le_trans (Nat.add_le_add_left size _) o.envelope.valid,
    fun _ hit => ⟨hit.1,Nat.lt_of_lt_of_le hit.2 (Nat.add_le_add_left size _)⟩⟩

theorem spill_port (o : Start l i d code initial)
    (h : Pinned l code initial (sitePC initial.rip 52) s)
    (guard : Guard initial s) (port : s.regs.rax = portOf i) :
    Replay initial.rip (continuation initial) s (takePortTrace initial.rip (top l))
      (takePortState initial.rip (top l) (portOf i) s) ∧
    Pinned l code initial (sitePC initial.rip 53) (takePortState initial.rip (top l) (portOf i) s) ∧
    Unchanged l (byteView s.mem) (byteView (takePortState initial.rip (top l) (portOf i) s).mem) := by
  have area := spill_area o
  have free (z : Nat) (hz : z < 8) : ¬ (callerCode initial).Contains (top l + BitVec.ofNat 64 z) :=
    fun hit => o.envelope.separate _ (o.image _ hit) (area.2 _ (in_word area.1 hz))
  obtain ⟨path,cur⟩ := takePort_run o.entry (h.cursor o guard)
    (show s.regs.rsp + 0#64 = top l by rw [BitVec.add_zero,h.sp]) port free
  have outside (q : Address) (miss : ¬ (spill l).Contains q) :
      (byteView (takePortState initial.rip (top l) (portOf i) s).mem).read8 q = (byteView s.mem).read8 q := by
    apply Bucket.X86_64.writeN_outside s.mem (top l) q (portOf i) 8
    intro j hj eq
    rw [eq] at miss
    exact miss (in_word area.1 hj)
  refine ⟨path,⟨cur.pc,h.sp,h.work,h.fixed,h.live,?_⟩,?_⟩
  · intro q hit
    apply Eq.trans _ (h.frame q hit)
    exact outside q (hit.elim (fun image inSlot => o.envelope.separate q image (area.2 q inSlot)) And.right)
  · intro q hit
    exact outside q (fun inSlot => o.envelope.apart q (.inr (area.2 q inSlot)) hit)

theorem reserve_rule (o : Start l i d code initial)
    (w : Inv l i d code initial .reserve s) (guard : Guard initial s)
    (host : Action.X86_64.PongHost code (actionGrant auth) (actionCall initial.rip (takePortState initial.rip (top l) (portOf i) s))) :
    Total (Step c) (Audit auth c) .reserve s (Inv l i d code initial .room) := by
  have arg : ActionArgs l (actionCall initial.rip (takePortState initial.rip (top l) (portOf i) s)) := reserve_args w
  obtain ⟨h,old,selected,seq,req,loc,len,ptr,size,port⟩ := w
  let mid := takePortState initial.rip (top l) (portOf i) s
  obtain ⟨first,pin,same⟩ := spill_port o h guard port
  have clean : Unchanged l (byteView initial.mem) (byteView mid.mem) :=
    fun q hit => (same q hit).trans (old q hit)
  have call := reserve_handoff o pin
  have second := action_call o.entry (pin.cursor o trivial) (o.child _)
  rw [pin.sp] at second
  have path := first.append second
  have data := (o.before.keep clean).keep call.setup.same
  have entry := action_entry o call arg data host
  obtain ⟨t,ys,run,_⟩ := (links.action.termination _ _ _ entry)
  refine ⟨⟨_,t,.reserve path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | reserve alt count child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path count
    have ret := action_return entry child
    obtain ⟨pins,borrowed,result⟩ := action_post o call arg data entry child
    have area := spill_area o
    have keep : SameBytes (byteView mid.mem) (byteView t'.mem) (spill l) :=
      ⟨area.1,fun q hit => borrowed q (.inr (area.2 q hit))⟩
    have stored : (byteView t'.mem).read64 (top l) = portOf i := by
      apply Eq.trans (keep.first (Nat.le_refl 8))
      rw [← byteView_read64]
      exact Bucket.X86_64.read_write_word _ _ _
    obtain ⟨rseq,rrequest,rptr,rsize⟩ := reserve_regs ret
    refine ⟨.reserve call arg data entry child,pins,selected,rseq.trans seq,rrequest.trans req,
      loc,len,rptr.trans ptr,rsize.trans size,stored,?_⟩
    rcases result with ⟨addr,ok⟩ | ⟨addr,short,unchanged⟩
    · exact .inl ⟨addr,⟨⟨ok.changed.room,ok.changed.used,fun q hit a b =>
        (ok.changed.untouched q hit a b).trans (clean q hit)⟩,ok.bytes⟩⟩
    · exact .inr ⟨addr,Nat.not_le.mpr short,fun q hit =>
        (unchanged q hit).trans (clean q hit)⟩

end Discv5.OnPong.X86_64
