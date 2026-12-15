import Proofs.Discv5OnAddNodeX86_64CopyRun
import Proofs.Discv5OnAddNodeCapacity

namespace Discv5.OnAddNode.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation platformState spills)
open Discv5.Bucket.X86_64 (offset_in writeN_outside read_write_word)

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

def invokeTrace (l : Layout) (base : Address) : List Access :=
  [event base 20,⟨sitePC base 21,7,none,some (l.decoder.base,8)⟩,
   event base 22,event base 23,⟨sitePC base 24,5,none,some (l.childSP,8)⟩]

def invoke (l : Layout) (base : Address) (s : Cpu) :=
  let a : Cpu := {s with
    mem := s.mem.writeSize .q l.decoder.base 10240
    regs := {s.regs with rsi := l.decoder.base, rdi := l.record.base, rdx := l.output.base}}
  (a.push .q (sitePC base 25)).setRip (childPC base .decode)

variable {l : Layout} {s t : Cpu}

theorem CopyResume.cursor (post : CopyResume l s t) (v : l.Valid) (h : HeaderEntry l s)
    (text : (callerCode s).Disjoint l.workspace) (stackText : (callerCode s).Disjoint l.stack) :
    Cursor s 20 t := by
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
  exact spills_outside h.save 6 (by decide) (opposite h.save.stackSeparate _ inside)

theorem invoke_run (post : CopyResume l s t) (v : l.Valid) (h : HeaderEntry l s)
    (text : (callerCode s).Disjoint l.workspace) (stackText : (callerCode s).Disjoint l.stack)
    (valid : canonical (childPC s.rip .decode) = true) :
    Replay s.rip (continuation s) t (invokeTrace l s.rip) (invoke l s.rip t) := by
  have c20 := post.cursor v h text stackText
  have a := c20.leaAt (j := 21) h.save .rsi .r15 13536 7 rfl rfl
  dsimp only at a
  rw [show t.regs.get .r15 + 13536 = l.decoder.base by
    change t.regs.r15 + 13536#64 = _
    rw [post.work]; rfl] at a
  obtain ⟨r20,c21⟩ := a
  obtain ⟨r21,c22⟩ := c21.store (j := 22) h.save .rsi 0 l.decoder.base 10240 7
    (BitVec.add_zero _) (.inl rfl) rfl
    (fun i hi hit => text _ hit ((Layout.decoder_inside v).2 _ (Layout.decoder_header v hi)))
  obtain ⟨r22,c23⟩ := c22.moveAt (j := 23) h.save .rdi .r12 3 rfl rfl
  obtain ⟨r23,c24⟩ := c23.leaAt (j := 24) h.save .rdx .r15 2264 7 rfl rfl
  have r24 := c24.call (j := 25) h.save .decode (-15612) rfl rfl rfl valid
  have full := r20.append (r21.append (r22.append (r23.append r24)))
  have link : t.regs.rsp-8#64 = l.childSP := by
    have eq := Layout.savedSP l
    rw [h.target] at eq
    rw [post.sp]
    exact eq
  simp only [invoke,movePC,putWord,Regs.get,Regs.set,post.record,post.work] at full ⊢
  rw [link] at full
  exact full

end Discv5.OnAddNode.X86_64
