import ImportedProofs.Discv5SendMessage.ARM64FieldReturn

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}

open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {base : Address} {next : Site} {child : State}

structure CopyHost (l : Layout) (code : Address → Prop) (s : State) : Prop where
  loaded : Copy.ARM64.ImageLoaded s.pc s.mem
  separate : ¬ Copy.ARM64.Within s.pc 48 (continuation s)
  codeValid : Region.Valid ⟨s.pc,48⟩
  image : ∀ k < 48, code (s.pc+BitVec.ofNat 64 k)
  write : s.mem.canWrite l.outgoingId.base 32 = true
  read : s.mem.canRead l.sourceId.base 32 = true
  aligned : (continuation s).toNat % 4 = 0
  exec : s.mem.canExec (continuation s) 4 = true

theorem copy_entry (v : l.Valid i) (sep : CodeSeparate l code) (a : l.isa = .arm64)
    (call : FieldCall s child l .copy base next code)
    (args : FieldArgs child l.outgoingId.base l.sourceId.base 32)
    (host : CopyHost l code child) : Copy.ARM64.Entry child := by
  obtain ⟨dst,src,len⟩ := args
  have width : Copy.ARM64.size child = 32 := by unfold Copy.ARM64.size; rw [len]; rfl
  refine ⟨⟨⟨host.loaded,call.running,host.separate⟩,rfl,?_,?_,?_,?_⟩,host.codeValid,?_,?_,?_,
    host.aligned,host.exec⟩
  · rw [dst,width]
    exact host.write
  · rw [src,width]
    exact host.read
  · rw [dst,width]
    rintro _ ⟨k,hk,rfl⟩ ⟨j,hj,eq⟩
    exact field_outside sep (copied_area v) host.image hj hk eq
  · rw [src,dst,width]
    rintro _ ⟨k,hk,rfl⟩ ⟨j,hj,eq⟩
    apply source_separate v _
    exact ⟨caller_region_contains_offset _ (source_area v).1 k hk,
      eq.symm ▸ caller_region_contains_offset _ (copied_area v).1 j hj⟩
  · rw [width,Copy.ARM64.source,src]
    exact (source_area v).1
  · rw [width,Copy.ARM64.destination,dst]
    exact (copied_area v).1
  · rw [call.sp,child_alignment v,Layout.linkBytes,a]
    rfl

structure PrefixHost (l : Layout) (code : Address → Prop) (base : Address) (s : State) : Prop where
  loaded : StoreBE.ARM64.HasImage base s.mem
  codeValid : (StoreBE.ARM64.codeRegion base).Valid
  image : ∀ k < 28, code (base+BitVec.ofNat 64 k)
  write : ∀ q, l.scratch.Contains q → s.mem.canWrite q 1 = true
  aligned : (continuation s).toNat % 4 = 0
  exec : s.mem.canExec (continuation s) 4 = true
  outside : ¬(StoreBE.ARM64.codeRegion base).Contains (continuation s)

theorem prefix_entry (v : l.Valid i) (sep : CodeSeparate l code) (a : l.isa = .arm64)
    (call : FieldCall s child l .storeBE base next code)
    {value : Address} (args : FieldArgs child l.nonce.base value 4)
    (host : PrefixHost l code (childPC base .storeBE) child) :
    StoreBE.ARM64.Entry (childPC base .storeBE) child := by
  obtain ⟨dst,_,len⟩ := args
  have width : (StoreBE.ARM64.output child).size = 4 := by
    change (child.readReg64 .x2).toNat = 4
    rw [len]
    rfl
  have loc : (StoreBE.ARM64.output child).base = l.nonce.base := dst
  have sub := count_area v
  refine ⟨host.loaded,call.running,call.pc,width.le.trans (by decide),host.codeValid,?_,?_,?_,
    host.aligned,host.exec,host.outside⟩
  · unfold Region.Valid
    rw [loc,width]
    exact sub.1
  · rw [loc,width]
    intro k hk
    exact ⟨host.write _ (sub.2 _ (caller_region_contains_offset _ sub.1 k hk)),
      fun j hj eq => field_outside sep sub host.image hk hj eq.symm⟩
  · rw [call.sp,child_alignment v,Layout.linkBytes,a]
    rfl

end Discv5.SendMessage.ARM64
