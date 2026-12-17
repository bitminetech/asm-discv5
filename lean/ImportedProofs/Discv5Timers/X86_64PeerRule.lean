import ImportedProofs.Discv5Timers.X86_64Audit

noncomputable section
namespace Discv5.Timers.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)
open Crypto.X86_64 (byteView byteView_read64)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

open PacketEncode.X86_64 (fixedRegs)

variable {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : Cpu}
variable {op : Op} {j : Nat} {c : Driver l i b allocated code initial}

variable {auth : MsgFinish.X86_64.Authority}

theorem scan_step (entry : SaveEntry initial) (canon : Canonical initial)
    (lt : j < NodeFind.slotCount) (h : Pinned l i code initial (.scan j) s)
    (args : Args l i allocated s (.scan j)) (data : PeerView l i (byteView s.mem))
    (valid : ∀ k < NodeFind.slotCount, node l k ≠ 0)
    : Pass auth c (.scan j) s (some (peerPoint (j+1))) := by
  obtain ⟨ptr,count,winner⟩ := args
  have g : Survey s (l.state+2096) i := by
    refine ⟨valid,?_,?_,?_⟩
    · exact fun k hk => data.marker k hk
    · exact fun k hk live => data.flag k hk live
    · exact fun k hk live idle => (by rw [byteView_read64]; exact data.check k hk live idle)
  obtain ⟨first,pc,u⟩ := seek_run entry h.pc (canon 43) (canon 44) g lt ptr winner h.clock
  obtain ⟨last,dst,ptr',count',mem⟩ := peer_iteration (table := l.state+2096)
    entry pc lt (u.slotEq.trans ptr) (u.countEq.trans count) (canon 32)
  have m := mem.trans u.memory
  have safe := stable_seek initial.rip (l.state+2096) i j s
  obtain ⟨stable,sp,st,clock,work⟩ := stable_loopPeer initial.rip (node l j)
    (remaining NodeFind.slotCount j) (remaining NodeFind.slotCount (j+1))
    (seekState initial.rip (l.state+2096) i j s)
  refine read_step (op := .scan j) trivial rfl (first.append last) m ?_
  refine peer_step (h.move dst (safe.trans stable) (sp.trans u.stackEq) (st.trans u.stateEq)
    (clock.trans u.nowEq) (work.trans u.scratchEq) (by rw [memory_eq m]; exact fun _ _ => rfl)) ptr' count' ?_ lt
  exact u.bestEq

end Discv5.Timers.X86_64
