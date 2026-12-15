import Proofs.Discv5OnAddNodeARM64Invoke

namespace Discv5.OnAddNode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation write64_bytes read64_write64)
open Discv5.Copy.ARM64 (writeBytes_outside writeBytes_perm)

set_option maxRecDepth 9000
set_option maxHeartbeats 1200000

structure DecodeSite (l : Layout) (s u : State) : Prop where
  pc : u.pc = childPC s.pc .decode
  ret : u.readReg64 .lr = sitePC s.pc 31
  live : u.status = .Running
  sp : u.sp = l.childSP
  input : u.readReg64 .x0 = l.record.base
  scratch : u.readReg64 .x1 = l.decoder.base
  output : u.readReg64 .x2 = l.output.base
  work : u.readReg64 (.gpr 28) = l.workspace.base
  record : u.readReg64 (.gpr 21) = l.record.base
  x18 : u.readReg64 (.gpr 18) = s.readReg64 (.gpr 18)
  platform : NodeFind.ARM64.keptMachine u = NodeFind.ARM64.keptMachine s
  bytes : RecordAt (recordView l u.mem.read8) l.wire
  capacity : u.mem.read64 l.decoder.base = 10240#64
  frame : ∀ a, ¬l.record.Contains a → ¬l.decoder.Contains a → u.mem.cells a = (spilled s).cells a
  perm : ∀ a, u.mem.perm a = s.mem.perm a
  eager : ∀ a, s.mem.isLazyFree a = false → u.mem.isLazyFree a = false

variable {l : Layout} {s t : State}

theorem decoder_site (post : CopyResume l s t) (v : l.Valid)
    (small : l.wire.size ≤ 300) : DecodeSite l s (invoke l s.pc t) := by
  let u := invoke l s.pc t
  have mem : u.mem = t.mem.write64 l.decoder.base 10240 := rfl
  have frame (a : Address) (miss : ¬l.decoder.Contains a) : u.mem.cells a = t.mem.cells a := by
    rw [mem,write64_bytes]
    apply writeBytes_outside
    rintro ⟨i,hi,rfl⟩
    exact miss (Layout.decoder_header v hi)
  have cap : u.mem.read64 l.decoder.base = 10240#64 := by rw [mem,read64_write64]; rfl
  have bytes : RecordAt (recordView l u.mem.read8) l.wire := by
    apply post.bytes.preserve v small
    intro a inside
    rw [Memory.read8,Memory.read8,frame a (Layout.record_decoder v a inside)]
  have perm (a : Address) : u.mem.perm a = s.mem.perm a := by
    rw [mem,write64_bytes,writeBytes_perm,post.perm]
  exact ⟨rfl,rfl,post.live,post.sp,rfl,rfl,rfl,post.work,post.record,post.x18,post.platform,bytes,cap,
    fun a w d => (frame a d).trans (post.frame a w),perm,
    fun a hit => eager_word t.mem l.decoder.base 10240 a (post.eager a hit)⟩

theorem prelude (proof : Equal Copy.ARM64.requirements)
    (v : l.Valid) (h : HeaderEntry l s) (small : l.wire.size ≤ 300)
    (event : EventBytes l s.mem.read8) (text : (callerCode s).Disjoint l.workspace)
    (loan : CopyLoad l s) :
    ∃ a b u trace, a = handoff l s.pc (checked l s) ∧ u = invoke l s.pc b ∧
      Replay s.pc (continuation s) s (prefixTrace l s ++ prepareTrace l s.pc) a ∧
      CopySite l s a ∧ Copy.ARM64.Entry a ∧ Copy.ARM64.Completed a b trace ∧
      trace.length = Target.arm64.copySteps l.wire.size ∧
      Replay s.pc (continuation s) b (invokeTrace l s.pc) u ∧ DecodeSite l s u := by
  have sep : l.record.Disjoint (callerCode s) :=
    fun a hit => opposite text a ((Layout.record_inside v).2 a hit)
  obtain ⟨a,setup,path,site⟩ := arrived v h small event sep loan.write
  obtain ⟨b,trace,done,steps,resume⟩ := copy_run proof v h small loan site
  exact ⟨a,b,invoke l s.pc b,trace,setup,rfl,path,site,site.entry v h small loan,done,steps,invoke_run resume v h text loan.write,
    decoder_site resume v small⟩

end Discv5.OnAddNode.ARM64
