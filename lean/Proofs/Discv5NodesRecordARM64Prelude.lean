import Proofs.Discv5NodesRecordARM64Invoke

namespace Discv5.NodesRecord.ARM64
open Discv5.OnAddNode (window_base Target RecordAt observeBytes observe_succ opposite)
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation write64_bytes read64_write64)
open Discv5.Copy.ARM64 (writeBytes_outside writeBytes_perm)

set_option maxRecDepth 9000
set_option maxHeartbeats 1200000

structure DecodeSite {l : Layout} (d : Descriptor l) (s u : State) : Prop where
  pc : u.pc = childPC s.pc .decode
  ret : u.readReg64 .lr = sitePC s.pc 49
  live : u.status = .Running
  sp : u.sp = l.childSP
  input : u.readReg64 .x0 = l.record.base
  scratch : u.readReg64 .x1 = l.decoder.base
  output : u.readReg64 .x2 = l.output.base
  work : u.readReg64 (.gpr 28) = l.workspace.base
  record : u.readReg64 (.gpr 22) = l.record.base
  x18 : u.readReg64 (.gpr 18) = s.readReg64 (.gpr 18)
  platform : NodeFind.ARM64.keptMachine u = NodeFind.ARM64.keptMachine s
  request : u.readReg64 (.gpr 20) = l.request.base
  lookup : u.readReg64 (.gpr 21) = l.lookup
  bytes : RecordAt (recordView l u.mem.read8) d.wire
  capacity : u.mem.read64 l.decoder.base = 10240#64
  frame : ∀ a, ¬l.record.Contains a → ¬l.decoder.Contains a → u.mem.cells a = (spilled s).cells a
  perm : ∀ a, u.mem.perm a = s.mem.perm a
  eager : ∀ a, s.mem.isLazyFree a = false → u.mem.isLazyFree a = false

variable {l : Layout} {d : Descriptor l} {s t : State}

theorem decoder_site (post : CopyResume d s t) (v : l.Valid)
    (small : d.wire.size ≤ 300) : DecodeSite d s (invoke l s.pc t) := by
  let u := invoke l s.pc t
  have mem : u.mem = t.mem.write64 l.decoder.base 10240 := rfl
  have frame (a : Address) (miss : ¬l.decoder.Contains a) : u.mem.cells a = t.mem.cells a := by
    rw [mem,write64_bytes]
    apply writeBytes_outside
    rintro ⟨i,hi,rfl⟩
    exact miss (Layout.decoder_header v hi)
  have cap : u.mem.read64 l.decoder.base = 10240#64 := by rw [mem,read64_write64]; rfl
  have bytes : RecordAt (recordView l u.mem.read8) d.wire := by
    apply record_preserved post.bytes v small
    intro a inside
    rw [Memory.read8,Memory.read8,frame a (Layout.record_decoder v a inside)]
  have perm (a : Address) : u.mem.perm a = s.mem.perm a := by
    rw [mem,write64_bytes,writeBytes_perm,post.perm]
  exact ⟨rfl,rfl,post.live,post.sp,rfl,rfl,rfl,post.work,post.record,post.x18,post.platform,post.request,post.lookup,bytes,cap,
    fun a w d => (frame a d).trans (post.frame a w),perm,
    fun a hit => OnAddNode.ARM64.eager_word t.mem l.decoder.base 10240 a (post.eager a hit)⟩

theorem prelude (proof : Equal Copy.ARM64.requirements)
    (v : l.Valid) (h : HeaderEntry l s) (small : d.wire.size ≤ 300)
    (grantLen : s.mem.canRead (l.item.base+16#64) 8 = true)
    (length : s.mem.read64 (l.item.base+16#64) = d.length)
    (grantOff : s.mem.canRead (l.item.base+8#64) 8 = true)
    (offset : s.mem.read64 (l.item.base+8#64) = BitVec.ofNat 64 d.payload)
    (event : WireBytes d s.mem.read8) (text : (callerCode s).Disjoint l.workspace)
    (loan : CopyLoad l s) :
    ∃ a b u trace, u = invoke l s.pc b ∧
      Replay s.pc (continuation s) s (arriveTrace d s) a ∧
      CopySite d s a ∧ Copy.ARM64.Entry a ∧ Copy.ARM64.Completed a b trace ∧
      trace.length = Target.arm64.copySteps d.wire.size ∧
      Replay s.pc (continuation s) b (invokeTrace l s.pc) u ∧ DecodeSite d s u := by
  have sep : l.record.Disjoint (callerCode s) :=
    fun a hit => opposite text a ((Layout.record_inside v).2 a hit)
  obtain ⟨a,path,site⟩ := arrived v h small event sep loan.write grantLen length grantOff offset
  obtain ⟨b,trace,done,steps,resume⟩ := copy_run proof v h small loan site
  exact ⟨a,b,invoke l s.pc b,trace,rfl,path,site,site.entry v h small loan,done,steps,invoke_run resume v h text loan.write,
    decoder_site resume v small⟩

end Discv5.NodesRecord.ARM64
