import ImportedProofs.Discv5SendMessage.ARM64Scan

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}

open Discv5.SessionFind.ARM64
open Crypto.ARM64.Imported (caller_region_contains_offset)

variable {base : Address} {prior : State}

structure FindHost (l : Layout) (code : Address → Prop) (s : State) : Prop where
  callerImage : SessionFind.ARM64.ImageLoaded s.pc s.mem
  calleeImage : Discv5.Model.ByteEqual.ARM64.ImageLoaded (SessionFind.ARM64.target s.pc) s.mem
  callerValid : (SessionFind.ARM64.callerCode s).Valid
  calleeValid : (SessionFind.ARM64.calleeCode s).Valid
  calleeBelow : 6688 ≤ s.pc.toNat
  separateCode : (SessionFind.ARM64.calleeCode s).Disjoint (SessionFind.ARM64.callerCode s)
  stackRead : ∀ i < 96, s.mem.canRead ((SessionFind.ARM64.stack s).base + BitVec.ofNat 64 i) 1 = true
  stackWrite : s.mem.canWrite (SessionFind.ARM64.stack s).base 96 = true
  returnOutside : ¬(SessionFind.ARM64.callerCode s).Contains (returnPC s) ∧ ¬(SessionFind.ARM64.calleeCode s).Contains (returnPC s)
  returnAligned : (returnPC s).toNat % 4 = 0
  returnExecutable : s.mem.canExec (returnPC s) 4 = true
  image : ∀ q, (SessionFind.ARM64.callerCode s).Contains q ∨ (SessionFind.ARM64.calleeCode s).Contains q → code q
  read : ∀ q, privateArea l q → s.mem.canRead q 1 = true
  contextGrant : s.mem.canRead (l.scratch.base+8) 8 = true
  marker : ∀ k < 256, s.mem.canRead ((l.slot k).base+64#64) 8 = true

theorem find_entry (v : l.Valid i) (sep : CodeSeparate l code) (a : l.isa = .arm64)
    (call : FieldCall prior s l .find base 27 code)
    (args : FindArgs s l) (data : Lookup s.mem l i)
    (host : FindHost l code s) :
    SessionFind.ARM64.Entry s := by
  obtain ⟨work,idReg,ep,root,tab,nv,ev,ni,ei,ci,ti⟩ := find_shape v data args
  obtain ⟨room,tableBound,_,_,_,idSize,epSize⟩ := lookup_areas v
  have fit : 96 ≤ l.frame.depth := by simp [Layout.frame,PacketEncode.Frame.depth,a]
  have ptr : s.sp = l.childSP := call.sp
  have sub (q) (h : (SessionFind.ARM64.stack s).Contains q) :=
    (Layout.frame_stack v).2 q (find_stack v a ptr q h)
  have lower : 96 ≤ (s.sp).toNat := by rw [ptr]; exact child_lower v fit
  have align : (s.sp).toNat % 16 = 0 := by
    rw [ptr,child_alignment v,Layout.linkBytes,a]
    rfl
  rw [← work] at room
  rw [← root] at tableBound
  have slot (k : Nat) : slotAddress (table s) k = (l.slot k).base := by
    unfold slotAddress
    rw [tab]
    exact slot_address l k
  have source (k : Nat) (hk : k < 256) (j : Nat) (hj : j < 112) :
      s.mem.canRead ((l.slot k).base + BitVec.ofNat 64 j) 1 = true := by
    have region := (Layout.slot_inside v hk).trans (Layout.session_inside v)
    exact host.read _ (.inr (.inl (region.2 _ (caller_region_contains_offset _ region.1 j hj))))
  refine ⟨call.running,host.callerImage,host.calleeImage,host.callerValid,host.calleeValid,
    host.calleeBelow,host.separateCode,lower,align,host.stackRead,host.stackWrite,room,ev,nv,
    tableBound,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,host.returnOutside,
    host.returnAligned,host.returnExecutable⟩
  · rw [tab]
    exact slot_nonzero (j := 0) v (by decide)
  · unfold context
    rw [work]
    exact host.contextGrant
  · rw [idReg]
    intro k hk
    exact host.read _ (private_read (Layout.target_read v) _
      (caller_region_contains_offset _ (Layout.target_read v).well.1 k (by rw [idSize]; exact hk)))
  · rw [ep]
    intro k hk
    exact host.read _ (private_read (Layout.endpoint_read v) _
      (caller_region_contains_offset _ (Layout.endpoint_read v).well.1 k (by rw [epSize]; exact hk)))
  · intro k hk
    rw [slot]
    exact host.marker k hk
  · intro k hk _ j hj
    rw [slot,BitVec.add_zero]
    exact source k hk j (by omega)
  · intro k hk _ j hj
    rw [slot,BitVec.add_assoc,← BitVec.ofNat_add]
    exact source k hk (32+j) (by omega)
  · exact fun q h st => (sep.text q (host.image q (.inl h))).1 (sub q st)
  · exact fun q h st => (sep.text q (host.image q (.inr h))).1 (sub q st)
  · exact fun q h st => v.stackScratch q ⟨sub q st,ci q h⟩
  · exact fun q h st => stack_read_disjoint v (Layout.target_read v) q ⟨sub q st,ni q h⟩
  · exact fun q h st => stack_read_disjoint v (Layout.endpoint_read v) q ⟨sub q st,ei q h⟩
  · exact fun q h st => v.stackState q ⟨sub q st,ti q h⟩

end Discv5.SendMessage.ARM64
