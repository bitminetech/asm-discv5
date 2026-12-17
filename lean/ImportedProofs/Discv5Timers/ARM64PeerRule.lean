import ImportedProofs.Discv5Timers.ARM64Audit

noncomputable section
namespace Discv5.Timers.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)


set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

open PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (pushed)

variable {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : State}
variable {op : Op} {j : Nat} {c : Driver l i b allocated code initial}

theorem scan_step (entry : SaveEntry initial)
    (lt : j < NodeFind.slotCount) (h : Pinned l i code initial (.scan j) s)
    (args : Args l i allocated s (.scan j)) (data : PeerView l i s.mem)
    (valid : ∀ k < NodeFind.slotCount, node l k ≠ 0)
    (g0 : ∀ k < NodeFind.slotCount, s.mem.canRead (node l k+104) 1 = true)
    (g1 : ∀ k < NodeFind.slotCount, s.mem.canRead (node l k+108) 1 = true)
    (g2 : ∀ k < NodeFind.slotCount, s.mem.canRead (node l k+128) 8 = true)
    : Pass c (.scan j) s (some (peerPoint (j+1))) := by
  obtain ⟨ptr,count,winner⟩ := args
  have g : Survey s (l.state+2096) i := by
    refine ⟨valid,?_,?_,?_,g0,g1,g2⟩
    · exact fun k hk => data.marker k hk
    · exact fun k hk live => data.flag k hk live
    · exact fun k hk live idle => data.check k hk live idle
  obtain ⟨first,pc,u⟩ := seek_run entry h.pc g lt ptr winner h.clock
  obtain ⟨last,dst,ptr',count',mem⟩ := peer_iteration (table := l.state+2096)
    entry pc lt (u.slotEq.trans ptr) (u.countEq.trans count)
  have m := mem.trans u.memory
  have safe := stable_seek initial.pc (l.state+2096) i j s
  obtain ⟨stable,sp,st,clock,work⟩ := stable_loopPeer initial.pc (node l j)
    (remaining NodeFind.slotCount j) (remaining NodeFind.slotCount (j+1))
    (seekState initial.pc (l.state+2096) i j s)
  refine read_step (op := .scan j) trivial rfl (first.append last) m ?_
  refine peer_step (h.move dst (safe.trans stable) (sp.trans u.stackEq) (st.trans u.stateEq)
    (clock.trans u.nowEq) (work.trans u.scratchEq) (by rw [memory_eq m]; exact fun _ _ => rfl)) ptr' count' ?_ lt
  exact u.bestEq

end Discv5.Timers.ARM64
