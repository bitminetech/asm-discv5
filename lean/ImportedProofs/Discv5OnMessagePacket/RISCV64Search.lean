import ImportedProofs.Discv5SendMessage.RISCV64Search

namespace Discv5.SendMessage.RISCV64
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

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {p : Placement} {s : Machine} {j : Nat} {code : Address → Prop}

open Discv5.SessionFind.RISCV64
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.Bucket.RISCV64 (savedGpr)
theorem packet_find_entry (v : l.Valid i) (sep : CodeSeparate l code) (a : l.isa = .riscv64)
    {base resume : Address} (pc : s.regs.get? .PC = some base)
    (sp : s.regs.get? .x2 = some l.childSP) (ra : s.regs.get? .x1 = some resume)
    (args : FindArgs s l) (data : Lookup (ramView p s) l i)
    (host : FindHost l code p base s) :
    SessionFind.RISCV64.Entry p s base := by
  obtain ⟨work,idReg,ep,root,tab,nv,ev,ni,ei,ci,ti⟩ := find_shape v data args
  obtain ⟨room,tableBound,_,ta,ca,_,_⟩ := lookup_areas v
  have fit : 112 ≤ l.frame.depth := by simp [Layout.frame,PacketEncode.Frame.depth,a]
  have ptr : SessionFind.RISCV64.stackPointer s = l.childSP := by unfold SessionFind.RISCV64.stackPointer; rw [sp]; rfl
  have sub (q) (h : (SessionFind.RISCV64.stack s).Contains q) :=
    (Layout.frame_stack v).2 q (find_stack v a ptr q h)
  have lower : 112 ≤ (SessionFind.RISCV64.stackPointer s).toNat := by rw [ptr]; exact child_lower v fit
  have align : (SessionFind.RISCV64.stackPointer s).toNat % 16 = 0 := by
    rw [ptr,child_alignment v,Layout.linkBytes,a]
    rfl
  rw [← work] at room
  rw [← root] at tableBound
  have ret : link s = resume := by unfold link; rw [ra]; rfl
  refine ⟨pc,host.alignment,host.callerValid,host.calleeValid,host.calleeBelow,
    host.callerLoaded,host.calleeLoaded,host.codeApart,by rw [ptr]; exact sp,align,lower,?_,
    by rw [work]; exact args.1,by rw [idReg]; exact args.2.1,by rw [ep]; exact args.2.2,
    room,tableBound,nv,ev,by rw [tab]; exact ta,?_,by rw [ret]; exact ra,
    host.linkAligned,host.linkExecutable,⟨host.linkOutside,?_⟩,host.saved,host.platform⟩
  · intro q st
    have stackMem := sub q st
    refine ⟨fun h => (sep.text q (host.image q h)).1 stackMem,?_⟩
    rintro (ctx|table|needle|endpoint)
    · exact v.stackScratch q ⟨stackMem,ci q ctx⟩
    · exact v.stackState q ⟨stackMem,ti q table⟩
    · exact stack_read_disjoint v (Layout.target_read v) q ⟨stackMem,ni q needle⟩
    · exact stack_read_disjoint v (Layout.endpoint_read v) q ⟨stackMem,ei q endpoint⟩
  · unfold context
    rw [work]
    exact ca
  · exact fun j hj h => (sep.text _ (host.resume j hj)).1 (sub _ h)

end Discv5.SendMessage.RISCV64
