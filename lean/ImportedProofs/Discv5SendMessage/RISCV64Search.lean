import ImportedProofs.Discv5SendMessage.RISCV64Scan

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
variable {base : Address} {prior : Machine}

structure FindHost (l : Layout) (code : Address → Prop) (placement : Placement) (base : Address) (s : Machine) : Prop where
  alignment : base.toNat % 4 = 0
  callerValid : (SessionFind.RISCV64.callerCode base).Valid
  calleeValid : (SessionFind.RISCV64.calleeCode base).Valid
  calleeBelow : 5888 ≤ base.toNat
  callerLoaded : SessionFind.RISCV64.Loaded placement s base
  calleeLoaded : Discv5.Model.ByteEqual.RISCV64.ImageMapped (view placement s) (SessionFind.RISCV64.target base)
  codeApart : (SessionFind.RISCV64.calleeCode base).Disjoint (SessionFind.RISCV64.callerCode base)
  linkAligned : (link s).toNat % 2 = 0
  linkExecutable : placement.executable (link s)
  platform : Boundary placement s base
  image : ∀ q, (SessionFind.RISCV64.callerCode base).Contains q ∨ (SessionFind.RISCV64.calleeCode base).Contains q → code q
  linkOutside : ¬ InputCode base (link s)
  resume : ∀ j < 4, code (link s + BitVec.ofNat 64 j)
  saved : ∀ i < 13, ∃ value, savedGpr s i = some value
  unique : ∀ q b, (scope l code).protected q → l.stack.Contains b →
    placement.physical q = placement.physical b → q = b

theorem find_entry (v : l.Valid i) (sep : CodeSeparate l code) (a : l.isa = .riscv64)
    (call : FieldCall p prior s l .find base 32 code)
    (args : FindArgs s l) (data : Lookup (ramView p s) l i)
    (host : FindHost l code p (childPC base .find) s) :
    SessionFind.RISCV64.Entry p s (childPC base .find) := by
  obtain ⟨work,idReg,ep,root,tab,nv,ev,ni,ei,ci,ti⟩ := find_shape v data args
  obtain ⟨room,tableBound,_,ta,ca,_,_⟩ := lookup_areas v
  have fit : 112 ≤ l.frame.depth := by simp [Layout.frame,PacketEncode.Frame.depth,a]
  have ptr : SessionFind.RISCV64.stackPointer s = l.childSP := by unfold SessionFind.RISCV64.stackPointer; rw [call.sp]; rfl
  have sub (q) (h : (SessionFind.RISCV64.stack s).Contains q) :=
    (Layout.frame_stack v).2 q (find_stack v a ptr q h)
  have lower : 112 ≤ (SessionFind.RISCV64.stackPointer s).toNat := by rw [ptr]; exact child_lower v fit
  have align : (SessionFind.RISCV64.stackPointer s).toNat % 16 = 0 := by
    rw [ptr,child_alignment v,Layout.linkBytes,a]
    rfl
  rw [← work] at room
  rw [← root] at tableBound
  have ret : link s = sitePC base 32 := by unfold link; rw [call.link]; rfl
  refine ⟨call.pc,host.alignment,host.callerValid,host.calleeValid,host.calleeBelow,
    host.callerLoaded,host.calleeLoaded,host.codeApart,by rw [ptr]; exact call.sp,align,lower,?_,
    by rw [work]; exact args.1,by rw [idReg]; exact args.2.1,by rw [ep]; exact args.2.2,
    room,tableBound,nv,ev,by rw [tab]; exact ta,?_,by rw [ret]; exact call.link,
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
