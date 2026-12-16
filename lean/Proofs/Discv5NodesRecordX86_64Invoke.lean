import Proofs.Discv5NodesRecordX86_64CopyRun
import Proofs.Discv5NodesRecordCapacity

namespace Discv5.NodesRecord.X86_64
open Discv5.OnAddNode (window_base Target RecordAt observeBytes observe_succ opposite)
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation platformState spills)
open Discv5.Bucket.X86_64 (offset_in writeN_outside read_write_word)

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

def invokeTrace (l : Layout) (base : Address) : List Access :=
  [event base 35,⟨sitePC base 36,7,none,some (l.decoder.base,8)⟩,
   event base 37,event base 38,⟨sitePC base 39,5,none,some (l.childSP,8)⟩]

def invoke (l : Layout) (base : Address) (s : Cpu) :=
  let a : Cpu := {s with
    mem := s.mem.writeSize .q l.decoder.base 10240
    regs := {s.regs with rsi := l.decoder.base, rdi := l.record.base, rdx := l.output.base}}
  (a.push .q (sitePC base 40)).setRip (childPC base .decode)

variable {l : Layout} {d : Descriptor l} {s t : Cpu}

theorem CopyResume.cursor (post : CopyResume d s t) (v : l.Valid) (h : HeaderEntry l s)
    (text : (callerCode s).Disjoint l.workspace) (stackText : (callerCode s).Disjoint l.stack) :
    Cursor s 35 t := by
  refine ⟨post.pc,post.live,?_⟩
  rw [ImageLoaded,← h.save.ownImage]
  unfold memoryImage
  apply List.map_congr_left
  intro i hi
  have inside := offset_in h.save.codeValid (List.mem_range.mp hi)
  have away := stackText _ inside
  apply congrArg UInt8.ofBitVec
  apply Eq.trans (post.frame _ (fun hit => text _ inside ((Layout.record_inside v).2 _ hit))
    (fun hit => away ((Layout.stack_partition v).2.1.2 _ hit)))
  exact local_outside h.save (opposite h.save.stackSeparate _ inside)

theorem invoke_run (post : CopyResume d s t) (v : l.Valid) (h : HeaderEntry l s)
    (text : (callerCode s).Disjoint l.workspace) (stackText : (callerCode s).Disjoint l.stack)
    (valid : canonical (childPC s.rip .decode) = true) :
    Replay s.rip (continuation s) t (invokeTrace l s.rip) (invoke l s.rip t) := by
  have c35 := post.cursor v h text stackText
  have a := c35.leaAt (j := 36) h.save .rsi .r15 13536 7 rfl rfl
  dsimp only at a
  rw [show t.regs.get .r15 + 13536 = l.decoder.base by
    change t.regs.r15 + 13536#64 = _
    rw [post.work]; rfl] at a
  obtain ⟨r35,c36⟩ := a
  obtain ⟨r36,c37⟩ := c36.store (j := 37) h.save .rsi 0 l.decoder.base 10240 7
    (BitVec.add_zero _) (.inl rfl) rfl
    (fun i hi hit => text _ hit ((Layout.decoder_inside v).2 _ (Layout.decoder_header v hi)))
  obtain ⟨r37,c38⟩ := c37.moveAt (j := 38) h.save .rdi .r13 3 rfl rfl
  obtain ⟨r38,c39⟩ := c38.leaAt (j := 39) h.save .rdx .r15 2264 7 rfl rfl
  have r39 := c39.call (j := 40) h.save .decode (-13179) rfl rfl rfl valid
  have full := r35.append (r36.append (r37.append (r38.append r39)))
  have link : t.regs.rsp-8#64 = l.childSP := by
    have eq := Layout.savedSP l
    rw [h.target] at eq
    rw [post.sp]
    exact eq
  simp only [invoke,movePC,putWord,Regs.get,Regs.set,post.record,post.work] at full ⊢
  rw [link] at full
  exact full

end Discv5.NodesRecord.X86_64
