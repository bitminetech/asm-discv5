import ImportedProofs.Discv5SendMessage.X86_64FieldReturn

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}

open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {base : Address} {next : Site} {child : Cpu} {g : Copy.X86_64.Grants}

structure CopyHost (l : Layout) (code : Address → Prop) (g : Copy.X86_64.Grants) (s : Cpu) : Prop where
  loaded : Copy.X86_64.ImageLoaded s.rip s.mem
  valid : (Copy.X86_64.code s).Valid
  image : ∀ q, (Copy.X86_64.code s).Contains q → code q
  canonicalRet : canonical (continuation s) = true
  outside : ¬ (Copy.X86_64.code s).Contains (continuation s)
  resume : g.executable (continuation s)
  exec : ∀ q, code q → g.executable q
  read : ∀ q, privateArea l q → g.readable q
  write : ∀ q, privateArea l q → g.writable q

theorem copy_entry (v : l.Valid i) (sep : CodeSeparate l code) (a : l.isa = .x86_64)
    (call : FieldCall s child l .copy base next code) (df : s.flags.df = false)
    (args : FieldArgs child l.outgoingId.base l.sourceId.base 32)
    (host : CopyHost l code g child) : Copy.X86_64.Entry g child := by
  obtain ⟨dst,src,len⟩ := args
  have source : Copy.X86_64.source child = ⟨l.sourceId.base,32⟩ := by
    unfold Copy.X86_64.source
    rw [src,len]
    rfl
  have target : Copy.X86_64.destination child = ⟨l.outgoingId.base,32⟩ := by
    unfold Copy.X86_64.destination
    rw [dst,len]
    rfl
  have ret := (return_area (s := child) v a call.sp).1
  refine ⟨host.loaded,call.running,call.forward.trans df,host.valid,?_,?_,ret.1,?_,?_,?_,?_,
    host.canonicalRet,host.outside,host.resume,fun q h => host.exec q (host.image q h),?_,
    fun q h => host.read q (.inl (ret.2 q h)),?_⟩
  · rw [source]
    exact (source_area v).1
  · rw [target]
    exact (copied_area v).1
  · rw [source,target]
    exact fun q h h' => source_separate v q ⟨h,h'⟩
  · rw [target]
    exact fun q h w => (sep.text q (host.image q h)).2 ((copied_area v).2 q w)
  · rw [target]
    exact fun q h w => v.stackScratch q ⟨ret.2 q h,(copied_area v).2 q w⟩
  · rw [call.sp,child_alignment v,Layout.linkBytes,a]
    rfl
  · rw [source]
    exact fun q h => host.read q (.inr (.inl ((source_area v).2 q h)))
  · rw [target]
    exact fun q h => host.write q (.inr (.inr (.inl ((copied_area v).2 q h))))

structure PrefixHost (code : Address → Prop) (base : Address) (s : Cpu) : Prop where
  loaded : StoreBE.X86_64.ImageLoaded base s.mem
  valid : (StoreBE.X86_64.codeRegion base).Valid
  image : ∀ k < 31, code (base+BitVec.ofNat 64 k)
  body : canonical (base+8#64) = true
  exitPC : canonical (base+30#64) = true
  canonicalRet : canonical (continuation s) = true
  outside : ¬ (StoreBE.X86_64.codeRegion base).Contains (continuation s)

theorem prefix_entry (v : l.Valid i) (sep : CodeSeparate l code) (a : l.isa = .x86_64)
    (call : FieldCall s child l .storeBE base next code)
    {value : Address} (args : FieldArgs child l.nonce.base value 4)
    (host : PrefixHost code (childPC base .storeBE) child) :
    StoreBE.X86_64.Entry (childPC base .storeBE) child := by
  obtain ⟨dst,_,len⟩ := args
  have target : StoreBE.X86_64.output child = ⟨l.nonce.base,4⟩ := by
    unfold StoreBE.X86_64.output
    rw [dst,len]
    rfl
  have ret := (return_area (s := child) v a call.sp).1
  have sub := count_area v
  refine ⟨host.loaded,call.running,call.pc,?_,host.valid,?_,ret.1,?_,?_,host.body,host.exitPC,
    host.canonicalRet,host.outside⟩
  · rw [target]
    exact (by decide : 4 ≤ 8)
  · rw [target]
    exact sub.1
  · rw [call.sp,child_alignment v,Layout.linkBytes,a]
    rfl
  · rw [dst,target]
    refine ⟨fun k hk j hj => field_outside sep sub host.image hk hj,?_⟩
    intro k hk j hj eq
    have byte := caller_region_contains_offset _ ret.1 j hj
    apply v.stackScratch _ ⟨ret.2 _ byte,?_⟩
    change l.scratch.Contains (child.regs.rsp + BitVec.ofNat 64 j)
    rw [eq]
    exact sub.2 _ (caller_region_contains_offset _ sub.1 k hk)

end Discv5.SendMessage.X86_64
