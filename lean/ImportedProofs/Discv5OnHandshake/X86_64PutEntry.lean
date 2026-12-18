import ImportedProofs.Discv5OnHandshake.X86_64PutStage

namespace Discv5.OnHandshake.X86_64
open SendMessage (Layout Within)
open OnMessagePacket (local_slice callSP childArea)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open SessionPut.ExpectedX86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open SessionPut.X86_64 (find_input_registers private_stack_spill find_stack_private wholeStack find_input_word)

set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : Input} {k : SessionKeys} {s t : Cpu}

open SessionFind.X86_64 (Authority)
open SessionPut.X86_64 (ownCode expected_stage termination_from_regions)

variable {text : Word → Prop} {ret : Word} {auth : Authority}

theorem put_termination (st : PutStack l s) (slot : SlotWindows l (selectedAddress s))
    (v : l.Valid d) (host : PutHost l ret s auth text)
    (valid : (ownCode s).Valid) (link : NodeAdd.X86_64.continuation s = ret)
    (stage : StagePolicy auth (putGrants auth) (putGrants auth) ret s) :
    TerminationPolicy auth (putGrants auth) (putGrants auth) ret s := by
  have code : (ownCode s).Disjoint (outputSlot s) := by
    intro a h out
    have low : s.rip.toNat ≤ a.toNat := h.1
    have hi : a.toNat < s.rip.toNat + SessionPut.Image.x86_64.length := h.2
    have eq : a = s.rip + BitVec.ofNat 64 (a.toNat - s.rip.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt
        (by have := a.isLt; omega : a.toNat - s.rip.toNat < 2^64),
        Nat.mod_eq_of_lt (by have := a.isLt; omega)]
      omega
    have htext := host.own_at (a.toNat - s.rip.toNat) (by omega)
    rw [← eq] at htext
    exact (host.separate _ htext).2 (slot.full.2 _ out)
  have result := termination_from_regions (expected_stage stage) st.lower st.upper valid code
    (fun a h hit => v.stackState a ⟨st.whole a h,slot.full.2 a hit⟩)
    (by change canonical (NodeAdd.X86_64.continuation s) = true; rw [link]; exact host.resume) link
  exact ⟨stage,result.tailCode,result.tailStack,result.stackLoan,result.stackCall,
    result.stackFirst,result.stackSecond,result.returnCanonical,result.returnStop⟩

theorem put_entry (v : l.Valid d) (arch : l.isa = .x86_64) (call : AtChild base l q .put s)
    (work : q.work = l.scratch.base) (data : Cache l i (byteView s.mem))
    (host : PutHost l (sitePC base (resumeSite .put)) s auth text)
    (valid : (ownCode s).Valid) :
    EntryPolicy auth (putGrants auth) (putGrants auth) (sitePC base (resumeSite .put)) s := by
  have args := put_args call work
  have area := put_areas v
  have st := put_stack_bounds v arch call
  have slot := slot_windows v (put_selected args data)
  have stage := put_stage v arch call args data st slot host
  refine ⟨put_termination st slot v host valid call.link stage,put_caller v st args slot,
    st.lower,st.upper,?_,?_,?_,host.images,host.images_separate st slot,call.forward,
    fun a h => host.executable a (host.own a h),
    fun a h => (host.find.read a (put_reads v st args data h)).1,?_⟩
  · rw [writeKeyLoan,args.write]
    exact area.write.1
  · rw [readKeyLoan,args.read]
    exact area.read.1
  · rw [clockLoan,args.work]
    exact area.clock.1
  · rintro a (stack|out)
    · exact host.find.write a (st.own _ stack)
    · exact host.write a (slot.full.2 _ out)

end Discv5.OnHandshake.X86_64
