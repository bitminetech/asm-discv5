import Proofs.Discv5NodesRecordX86_64Invoke

namespace Discv5.NodesRecord.X86_64
open Discv5.OnAddNode (window_base Target RecordAt observeBytes observe_succ opposite)
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation platformState spills)
open Discv5.Bucket.X86_64 (offset_in writeN_outside read_write_word read_word_unchanged)

set_option maxRecDepth 9000
set_option maxHeartbeats 1100000

structure DecodeSite {l : Layout} (d : Descriptor l) (s u : Cpu) : Prop where
  pc : u.rip = childPC s.rip .decode
  ret : Copy.X86_64.continuation u = sitePC s.rip 40
  live : u.ms = none
  sp : u.regs.rsp = l.childSP
  input : u.regs.rdi = l.record.base
  scratch : u.regs.rsi = l.decoder.base
  output : u.regs.rdx = l.output.base
  work : u.regs.r15 = l.workspace.base
  record : u.regs.r13 = l.record.base
  platform : platformState u = platformState s
  request : u.regs.rbp = l.request.base
  lookup : u.regs.r12 = l.lookup
  bytes : RecordAt (recordView l u.mem.read) d.wire
  capacity : u.mem.readSize .q l.decoder.base = 10240#64
  frame : ∀ a, ¬l.record.Contains a → ¬l.link.Contains a → ¬l.decoder.Contains a →
    u.mem.read a = (savedMemory s d.lengthWord).read a

variable {l : Layout} {d : Descriptor l} {s t : Cpu}

theorem decoder_site (post : CopyResume d s t) (v : l.Valid) (h : HeaderEntry l s)
    (small : d.wire.size ≤ 300) : DecodeSite d s (invoke l s.rip t) := by
  let u := invoke l s.rip t
  let m := t.mem.writeSize .q l.decoder.base 10240
  have link : t.regs.rsp-8#64 = l.childSP := by
    have eq := Layout.savedSP l
    rw [h.target] at eq
    rw [post.sp]; exact eq
  have mem : u.mem = m.writeSize .q l.childSP (sitePC s.rip 40) := by rw [← link]; rfl
  have ret : Copy.X86_64.continuation u = sitePC s.rip 40 := by
    rw [Copy.X86_64.continuation,mem,show u.regs.rsp = l.childSP from link,read_write_word]
  have away (a : Address) (out : ¬l.link.Contains a) : u.mem.read a = m.read a := by
    rw [mem]
    apply writeN_outside
    intro i hi eq
    apply out
    rw [eq]
    exact offset_in (Layout.stack_partition v).2.1.1 (by rw [Layout.link,h.target]; exact hi)
  have frame (a : Address) (out : ¬l.link.Contains a) (miss : ¬l.decoder.Contains a) :
      u.mem.read a = t.mem.read a :=
    (away a out).trans (writeN_outside _ _ _ _ 8 (fun _ hi eq => miss (eq ▸ Layout.decoder_header v hi)))
  have cap : u.mem.readSize .q l.decoder.base = 10240#64 :=
    (read_word_unchanged (a := u.mem) (b := m) l.decoder.base
      (fun _ hi => away _ (Layout.decoder_link v _ (Layout.decoder_header v hi)))).trans (read_write_word _ _ _)
  refine ⟨rfl,ret,post.live,link,rfl,rfl,rfl,post.work,post.record,post.platform,post.request,post.lookup,?_,cap,
    fun a w k d => (frame a k d).trans (post.frame a w k)⟩
  exact record_preserved post.bytes v small (fun a hit => frame a (Layout.record_link v a hit) (Layout.record_decoder v a hit))

theorem prelude (proof : Equal Copy.X86_64.requirements)
    {g : Copy.X86_64.Grants} (v : l.Valid) (h : HeaderEntry l s) (small : d.wire.size ≤ 300)
    (canonicalShort : canonical (sitePC s.rip 21) = true)
    (length : s.mem.readSize .q (l.item.base+16#64) = d.length)
    (offset : s.mem.readSize .q (l.item.base+8#64) = BitVec.ofNat 64 d.payload)
    (event : WireBytes d s.mem.read) (text : (callerCode s).Disjoint l.workspace)
    (stackText : (callerCode s).Disjoint l.stack)
    (copyValid : canonical (childPC s.rip .copy) = true)
    (decodeValid : canonical (childPC s.rip .decode) = true) (loan : CopyLoad l g s) :
    ∃ a b u trace, u = invoke l s.rip b ∧
      Replay s.rip (continuation s) s (arriveTrace d s) a ∧
      CopySite d s a ∧ Copy.X86_64.Entry g a ∧ Copy.X86_64.Completed a b trace ∧
      trace.length = Target.x86_64.copySteps d.wire.size ∧
      Replay s.rip (continuation s) b (invokeTrace l s.rip) u ∧ DecodeSite d s u := by
  have sep : l.record.Disjoint (callerCode s) :=
    fun a hit => opposite text a ((Layout.record_inside v).2 a hit)
  obtain ⟨a,path,site⟩ := arrived v h small event sep canonicalShort length offset copyValid
  obtain ⟨b,trace,done,steps,resume⟩ := copy_run proof v h small loan site
  exact ⟨a,b,invoke l s.rip b,trace,rfl,path,site,site.entry v h small loan,done,steps,invoke_run resume v h text stackText decodeValid,
    decoder_site resume v h small⟩

end Discv5.NodesRecord.X86_64
