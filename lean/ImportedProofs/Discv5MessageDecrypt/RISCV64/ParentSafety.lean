import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentChildGrants

namespace Discv5.MessageDecrypt.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Reference (AES128Key ByteList)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Discv5.Copy.RISCV64 (Placement)

set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

theorem short_borrows {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {linked : LinkedImage} {s : CPU} {schedule : PeerPlan layout ordinary} {tick : Nat} {m final : RegisterMachine}
    {packet : ByteList} {header : Header} {key : AES128Key} {capacity : Nat} {events : List Access}
    (entry : ParentEntry linked s packet header key capacity)
    (run : ShortRun layout ordinary linked s schedule tick m final events) :
    BoundedAccess (parentScope linked s packet capacity) events := by
  obtain ⟨_,_,_,reject,restore,ret,trace⟩ := run
  have sp : (restoreRights s (rejectStatus.step (guardChecked linked s))).reg 2#5 = privateStack s := by
    change (rejectStatus.step (guardChecked linked s)).reg 2#5 = _
    simpa [rejectStatus, Instruction.step, reg_put, reg_advance] using (parent_gate entry).sp
  rw [trace, shortEvents, returnEvents]
  apply borrow_append
  · exact local_access_borrows reject (by rw [reject_data]; exact fun _ h => False.elim (List.not_mem_nil h))
  · exact borrow_append (local_access_borrows restore (restore_data_borrows entry sp))
      (local_access_borrows ret (by rw [finish_data]; exact fun _ h => False.elim (List.not_mem_nil h)))

theorem long_borrows {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {linked : LinkedImage} {s : CPU} {schedule : PeerPlan layout ordinary} {tick : Nat} {m final : RegisterMachine}
    {packet : ByteList} {header : Header} {key : AES128Key} {capacity : Nat} {events : List Access}
    (entry : ParentEntry linked s packet header key capacity)
    (enough : 17 ≤ (sealed packet.bytes header).size)
    (run : LongRun layout ordinary linked s packet header key capacity schedule tick m final events) :
    BoundedAccess (parentScope linked s packet capacity) events := by
  obtain ⟨_,_,_,_,_,_,copied,gcmOut,_,call,opening,prep,_,_,_,openLocal,_,link,_,argInput,argAad,argOutput,_,_,_,_,_,
    _,_,childBorrows,_,_,_,_,logicalMid,_,restore,finish,sp,trace⟩ := run
  rw [trace, longEvents, returnEvents]
  have child : BoundedAccess (parentScope linked s packet capacity)
      (opening.flatten.flatMap Discv5.Reseed.RISCV64.nativeObservation) := by
    intro a seen
    obtain ⟨access, trace, granule⟩ := List.mem_flatMap.mp seen
    obtain ⟨group, timeline, member⟩ := List.mem_flatten.mp trace
    exact open_access_lift entry link.1 link.2 argInput argAad argOutput (childBorrows group timeline access member a granule)
  have restoreSP : (restoreRights s (translateNative gcmOut)).reg 2#5 = privateStack s := sp
  have restoration := local_access_borrows restore (restore_data_borrows entry restoreSP)
  have ending := local_access_borrows (s := s) (packet := packet) (capacity := capacity) finish (by rw [finish_data]; exact fun _ h => False.elim (List.not_mem_nil h))
  have prepare := local_access_borrows prep (copy_prep_data_borrows entry (parent_gate entry))
  have enter := local_access_borrows (s := s) (packet := packet) (capacity := capacity) openLocal (by
    rw [data_of_observations _ _ (before_open_scalar linked), open_prepare_observations]
    exact fun _ h => False.elim (List.not_mem_nil h))
  have copy := copy_trace_borrows entry (parent_gate entry) enough
  have status := site_fetch_borrows (s := s) (packet := packet) (capacity := capacity)
    (block := statusSites linked gcmOut) (fun _ inside => status_members (s := gcmOut) inside)
  apply borrow_append _ (borrow_append restoration ending)
  exact borrow_append (borrow_append (borrow_append (borrow_append (borrow_append (borrow_append prepare
    (local_fetch_borrows (member linked .copy))) copy) enter) (local_fetch_borrows (member linked .gcm))) child) status

theorem whole_borrows {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {linked : LinkedImage} {s : CPU} {schedule : PeerPlan layout ordinary} {tick : Nat} {m final : RegisterMachine}
    {packet : ByteList} {header : Header} {key : AES128Key} {capacity : Nat} {events : List Access}
    (entry : ParentEntry linked s packet header key capacity)
    (run : WholeRun layout ordinary linked s packet header key capacity m schedule tick events final) :
    BoundedAccess (parentScope linked s packet capacity) events := by
  obtain ⟨_,_,⟨_,setup,_⟩,trace,tail⟩ := run
  rw [trace, prefixEvents]
  apply borrow_append (borrow_append (local_access_borrows setup (setup_data_borrows entry))
    (site_fetch_borrows (fun _ hit => guard_members hit)))
  by_cases short : (sealed packet.bytes header).size < 17
  · rw [if_pos short] at tail
    exact short_borrows entry tail
  · rw [if_neg short] at tail
    exact long_borrows entry (Nat.le_of_not_lt short) tail

#print axioms whole_borrows
end Discv5.MessageDecrypt.RISCV64
