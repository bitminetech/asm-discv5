import ImportedProofs.Discv5Timers.RISCV64Audit

noncomputable section
namespace Discv5.Timers.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view Access advanceData)
open Discv5.NodeAdd.RISCV64 (Kept branchState)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.LogDistance.RISCV64 (link)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

open PacketEncode.RISCV64 (fixedRegs)
open RequestDispatch.RISCV64 (Known)
open Discv5.Bucket.RISCV64 (pushState savedGpr)

variable {p : Placement} {base : Word} {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : Machine}
variable {op : Op} {j : Nat} {c : Driver p base l i b allocated code initial}

theorem scan_step (entry : Guard p base initial s)
    (lt : j < NodeFind.slotCount) (h : Pinned p base l i code initial (.scan j) s)
    (args : Args l i allocated s (.scan j)) (data : PeerView l i (ramView p s))
    (valid : ∀ k < NodeFind.slotCount, node l k ≠ 0)
    (g0 : ∀ k < NodeFind.slotCount, ∀ t, Kept s t → t.mem = s.mem → ByteRead p t (node l k+104))
    (g1 : ∀ k < NodeFind.slotCount, ∀ t, Kept s t → t.mem = s.mem → ByteRead p t (node l k+108))
    (g2 : ∀ k < NodeFind.slotCount, ∀ t, Kept s t → t.mem = s.mem → WordRead p t (node l k+128))
    : Pass c (.scan j) s (some (peerPoint (j+1))) := by
  obtain ⟨ptr,count,winner⟩ := args
  have g : Survey p s (l.state+2096) i := by
    refine ⟨valid,?_,?_,?_,g0,g1,g2⟩
    · exact fun k hk => (congrArg (fun z : BitVec 8 => z.zeroExtend 64) (data.marker k hk))
    · exact fun k hk live => (congrArg (fun z : BitVec 8 => z.zeroExtend 64) (data.flag k hk live))
    · exact fun k hk live idle => (by rw [← view_word]; exact data.check k hk live idle)
  obtain ⟨first,ku,pc,u⟩ := seek_run entry h.pc g lt ptr winner h.clock
  obtain ⟨last,_,dst,ptr',count',mem⟩ := peer_iteration (table := l.state+2096)
    (fun v a e => entry v (ku.trans a) (e.trans u.memory)) pc lt (u.slotEq.trans ptr) (u.countEq.trans count)
  have m := mem.trans u.memory
  have safe := stable_seek base (l.state+2096) i j s
  obtain ⟨stable,sp,st,clock,work⟩ := stable_loopPeer base (node l j)
    (remaining NodeFind.slotCount j) (remaining NodeFind.slotCount (j+1))
    (seekState base (l.state+2096) i j s)
  refine read_step (op := .scan j) trivial rfl (first.append last) m ?_
  refine peer_step (h.move dst (safe.trans stable) (sp.trans u.stackEq) (st.trans u.stateEq)
    (clock.trans u.nowEq) (work.trans u.scratchEq) (by rw [memory_eq m p]; exact fun _ _ => rfl)) ptr' count' ?_ lt
  simp (disch := decide) only [morePeersState,nextPeerState,branch_reg,advance_other]
  exact u.bestEq

end Discv5.Timers.RISCV64
