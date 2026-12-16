import ImportedProofs.Discv5SendMessage.RISCV64FieldReturn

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

open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.PacketEncode.RISCV64 (seqPlacement)
variable {base : Address} {next : SiteIndex} {child : Machine}

structure CopyHost (p : Placement) (code : Address → Prop) (base : Address) (s : Machine) : Prop where
  loaded : Copy.RISCV64.CodeLoaded (copyPlacement p) base s
  valid : (Copy.RISCV64.codeRegion base).Valid
  image : ∀ q, (Copy.RISCV64.codeRegion base).Contains q → code q
  aligned : base.toNat % 4 = 0
  even : Sail.BitVec.access (Copy.RISCV64.link s) 0 = 0#1
  exec : p.executable (Copy.RISCV64.link s)
  outside : ¬ (Copy.RISCV64.codeRegion base).Contains (Copy.RISCV64.link s)
  ram : Copy.RISCV64.LinuxBoundary (copyPlacement p) s (Copy.RISCV64.codeRegion base)
    (Copy.RISCV64.input s) (Copy.RISCV64.output s)

theorem copy_regs (args : FieldArgs child l.outgoingId.base l.sourceId.base 32) :
    Copy.RISCV64.pointer child = l.outgoingId.base ∧ Copy.RISCV64.sourcePointer child = l.sourceId.base ∧
      Copy.RISCV64.count child = 32#64 := by
  obtain ⟨dst,src,len⟩ := args
  unfold Copy.RISCV64.pointer Copy.RISCV64.sourcePointer Copy.RISCV64.count
  rw [dst,src,len]
  exact ⟨rfl,rfl,rfl⟩

theorem copy_entry (v : l.Valid i) (sep : CodeSeparate l code) (a : l.isa = .riscv64)
    (call : FieldCall p s child l .copy base next code)
    (args : FieldArgs child l.outgoingId.base l.sourceId.base 32)
    (host : CopyHost p code (childPC base .copy) child) :
    Copy.RISCV64.Entry (copyPlacement p) (childPC base .copy) child := by
  obtain ⟨dst,src,num⟩ := copy_regs args
  have ret : Copy.RISCV64.link child = sitePC base next := by
    unfold Copy.RISCV64.link
    rw [call.link]
    rfl
  have target : Copy.RISCV64.output child = ⟨l.outgoingId.base,32⟩ := by
    unfold Copy.RISCV64.output
    rw [dst,num]
    rfl
  have source : Copy.RISCV64.input child = ⟨l.sourceId.base,32⟩ := by
    unfold Copy.RISCV64.input
    rw [src,num]
    rfl
  refine ⟨host.loaded,call.pc,by rw [dst]; exact args.1,by rw [src]; exact args.2.1,
    by rw [num]; exact args.2.2,by rw [ret]; exact call.link,host.valid,?_,?_,?_,?_,host.aligned,
    ⟨l.childSP,call.sp,?_⟩,host.even,host.exec,host.outside,host.ram⟩
  · rw [source]
    exact (source_area v).1
  · rw [source,target]
    exact fun q h w => source_separate v q ⟨h,w⟩
  · rw [target]
    exact (copied_area v).1
  · rw [target]
    exact fun q h w => (sep.text q (host.image q h)).2 ((copied_area v).2 q w)
  · rw [child_alignment v,Layout.linkBytes,a]
    rfl

structure PrefixHost (p : Placement) (code : Address → Prop) (base : Address) (s : Machine) : Prop where
  loaded : StoreBE.RISCV64.CodeLoaded (seqPlacement p) base s
  valid : (StoreBE.RISCV64.codeRegion base).Valid
  image : ∀ q, (StoreBE.RISCV64.codeRegion base).Contains q → code q
  aligned : base.toNat % 4 = 0
  even : Sail.BitVec.access (StoreBE.RISCV64.link s) 0 = 0#1
  exec : p.executable (StoreBE.RISCV64.link s)
  outside : ¬ (StoreBE.RISCV64.codeRegion base).Contains (StoreBE.RISCV64.link s)
  ram : StoreBE.RISCV64.LinuxBoundary (seqPlacement p) s (StoreBE.RISCV64.codeRegion base)
    (StoreBE.RISCV64.output s)

theorem prefix_regs {value : Address} (args : FieldArgs child l.nonce.base value 4) :
    StoreBE.RISCV64.pointer child = l.nonce.base ∧ StoreBE.RISCV64.inputValue child = value ∧
      StoreBE.RISCV64.count child = 4#64 := by
  obtain ⟨dst,src,len⟩ := args
  unfold StoreBE.RISCV64.pointer StoreBE.RISCV64.inputValue StoreBE.RISCV64.count
  rw [dst,src,len]
  exact ⟨rfl,rfl,rfl⟩

theorem prefix_entry (v : l.Valid i) (sep : CodeSeparate l code) (a : l.isa = .riscv64)
    (call : FieldCall p s child l .storeBE base next code)
    {value : Address} (args : FieldArgs child l.nonce.base value 4)
    (host : PrefixHost p code (childPC base .storeBE) child) :
    StoreBE.RISCV64.Entry (seqPlacement p) (childPC base .storeBE) child := by
  obtain ⟨dst,src,num⟩ := prefix_regs args
  have ret : StoreBE.RISCV64.link child = sitePC base next := by
    unfold StoreBE.RISCV64.link
    rw [call.link]
    rfl
  have target : StoreBE.RISCV64.output child = ⟨l.nonce.base,4⟩ := by
    unfold StoreBE.RISCV64.output
    rw [dst,num]
    rfl

  refine ⟨host.loaded,call.pc,by rw [dst]; exact args.1,by rw [src]; exact args.2.1,
    by rw [num]; exact args.2.2,by rw [ret]; exact call.link,?_,host.valid,?_,?_,host.aligned,
    ⟨l.childSP,call.sp,?_⟩,host.even,host.exec,host.outside,host.ram⟩
  · rw [target]
    exact (by decide : 4 ≤ 8)
  · rw [target]
    exact (count_area v).1
  · rw [target]
    exact fun q h w => (sep.text q (host.image q h)).2 ((count_area v).2 q w)
  · rw [child_alignment v,Layout.linkBytes,a]
    rfl

end Discv5.SendMessage.RISCV64
