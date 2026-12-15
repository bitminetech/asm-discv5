import Proofs.Discv5OnAddNodeX86_64Invoke

namespace Discv5.OnAddNode.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation platformState spills)
open Discv5.Bucket.X86_64 (offset_in writeN_outside read_write_word read_word_unchanged)

set_option maxRecDepth 9000
set_option maxHeartbeats 1100000

structure DecodeSite (l : Layout) (s u : Cpu) : Prop where
  pc : u.rip = childPC s.rip .decode
  ret : Copy.X86_64.continuation u = sitePC s.rip 25
  live : u.ms = none
  sp : u.regs.rsp = l.childSP
  input : u.regs.rdi = l.record.base
  scratch : u.regs.rsi = l.decoder.base
  output : u.regs.rdx = l.output.base
  work : u.regs.r15 = l.workspace.base
  record : u.regs.r12 = l.record.base
  platform : platformState u = platformState s
  bytes : RecordAt (recordView l u.mem.read) l.wire
  capacity : u.mem.readSize .q l.decoder.base = 10240#64
  frame : ∀ a, ¬l.record.Contains a → ¬l.link.Contains a → ¬l.decoder.Contains a →
    u.mem.read a = (spills s 6).read a

variable {l : Layout} {s t : Cpu}

theorem decoder_site (post : CopyResume l s t) (v : l.Valid) (h : HeaderEntry l s)
    (small : l.wire.size ≤ 300) : DecodeSite l s (invoke l s.rip t) := by
  let u := invoke l s.rip t
  let m := t.mem.writeSize .q l.decoder.base 10240
  have link : t.regs.rsp-8#64 = l.childSP := by
    have eq := Layout.savedSP l
    rw [h.target] at eq
    rw [post.sp]; exact eq
  have mem : u.mem = m.writeSize .q l.childSP (sitePC s.rip 25) := by rw [← link]; rfl
  have ret : Copy.X86_64.continuation u = sitePC s.rip 25 := by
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
  refine ⟨rfl,ret,post.live,link,rfl,rfl,rfl,post.work,post.record,post.platform,?_,cap,
    fun a w k d => (frame a k d).trans (post.frame a w k)⟩
  exact post.bytes.preserve v small (fun a hit => frame a (Layout.record_link v a hit) (Layout.record_decoder v a hit))

theorem prelude (proof : Equal Copy.X86_64.requirements)
    {g : Copy.X86_64.Grants} (v : l.Valid) (h : HeaderEntry l s) (small : l.wire.size ≤ 300)
    (event : EventBytes l s.mem.read) (text : (callerCode s).Disjoint l.workspace)
    (stackText : (callerCode s).Disjoint l.stack)
    (copyValid : canonical (childPC s.rip .copy) = true)
    (decodeValid : canonical (childPC s.rip .decode) = true) (loan : CopyLoad l g s) :
    ∃ a b u trace, a = handoff l s.rip (checked l s) ∧ u = invoke l s.rip b ∧
      Replay s.rip (continuation s) s (prefixTrace l s ++ prepareTrace l s.rip l.saved.base) a ∧
      CopySite l s a ∧ Copy.X86_64.Entry g a ∧ Copy.X86_64.Completed a b trace ∧
      trace.length = Target.x86_64.copySteps l.wire.size ∧
      Replay s.rip (continuation s) b (invokeTrace l s.rip) u ∧ DecodeSite l s u := by
  have sep : l.record.Disjoint (callerCode s) :=
    fun a hit => opposite text a ((Layout.record_inside v).2 a hit)
  obtain ⟨a,setup,path,site⟩ := arrived v h small event sep copyValid
  obtain ⟨b,trace,done,steps,resume⟩ := copy_run proof v h small loan site
  exact ⟨a,b,invoke l s.rip b,trace,setup,rfl,path,site,site.entry v h small loan,done,steps,invoke_run resume v h text stackText decodeValid,
    decoder_site resume v h small⟩

end Discv5.OnAddNode.X86_64
