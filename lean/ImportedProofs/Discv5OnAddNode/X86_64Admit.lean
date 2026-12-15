import ImportedProofs.Discv5OnAddNode.X86_64Reject
import Proofs.Discv5OnAddNodeX86_64NodeLoad

namespace Discv5.OnAddNode.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in writeN_outside read_write_word)
open Discv5.NodeAdd.X86_64 (Grants view recordBase enrBase continuation)
open Crypto.X86_64 (platformState)

set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

structure Admitted (l : Layout) (g : Grants) (s t : Cpu) (r : ENRDecode.CheckedRecord) : Prop where
  selected : accepted l.wire = some r
  site : NodeSite l g t
  raw : RecordAt (atBase t.mem (recordBase t)) l.wire
  published : Published (atBase t.mem (enrBase t)) r
  table : TableSame (view t) (view s)
  pc : t.rip = childPC s.rip .addNode
  ret : continuation t = sitePC s.rip 31
  keep : Retained l s t
  platform : platformState t = platformState s
  outer : ∀ a, ¬l.workspace.Contains a → ¬l.stack.Contains a → t.mem.read a = s.mem.read a

variable {l : Layout} {g : Grants} {s u : Cpu}

private theorem prepare {t : Cpu} {r : ENRDecode.CheckedRecord}
    (post : DecodeResume l s u) (v : l.Valid) (h : HeaderEntry l s)
    (load : NodeLoad l g s) (ok : accepted l.wire = some r)
    (pub : Published (atBase u.mem l.output.base) r)
    (pc : t.rip = childPC s.rip .addNode) (live : t.ms = none)
    (work : t.regs.rdi = l.workspace.base) (out : t.regs.rsi = l.output.base)
    (record : t.regs.rdx = l.record.base) (sp : t.regs.rsp = l.childSP)
    (ret : continuation t = sitePC s.rip 31) (platform : platformState t = platformState s)
    (away : ∀ a, ¬l.link.Contains a → t.mem.read a = u.mem.read a) : Admitted l g s t r := by
  have outside (a : Address) (k : ¬l.stack.Contains a) : ¬l.link.Contains a :=
    fun x => k ((Layout.stack_partition v).2.1.2 a x)
  have outer (a : Address) (w : ¬l.workspace.Contains a) (k : ¬l.stack.Contains a) :
      t.mem.read a = s.mem.read a := (away a (outside a k)).trans (post.outer v h a w k)
  have unchanged (a : Address) (hit : l.context.Contains a ∨ l.stateRegion.Contains a) :
      t.mem.read a = s.mem.read a := by
    obtain ⟨w,d,o,k⟩ := protected_inputs v hit
    have miss : ¬(stack s).Contains a := by
      rw [saved_region h]
      exact fun x => k ((Layout.stack_partition v).1.2 a x)
    exact (away a (outside a k)).trans ((post.frame a w (outside a k) d o
      (fun x => k ((Layout.stack_partition v).2.2.1.2 a x))).trans (spills_outside h.save 6 (by decide) miss))
  have df : t.flags.df = s.flags.df := congrArg (fun x => x.2.2.2.2.2) platform
  obtain ⟨site,table⟩ := load.at_call v h live (df.trans load.clear) pc work out record sp ret outer unchanged
  refine ⟨ok,site,?_,?_,table,pc,ret,⟨fun a outside =>
    (away a outside.link).trans ((post.retained v).cells a outside)⟩,platform,outer⟩
  · rw [site.recordAt]
    exact post.bytes.preserve (n := t.mem.read) v (valid_length ok).2 (fun a hit => away a (Layout.record_link v a hit))
  · rw [site.outputAt]
    have size := (authentication (selection.mp ok).2.2).keySize
    refine Published.preserve pub size ?_
    intro i hi
    have hit := offset_in (Layout.output_inside v).1 (show i < l.output.size by change i < 3208; omega)
    exact away _ (outside _ (v.workspaceStack _ ((Layout.output_inside v).2 _ hit)))

private theorem send_spec (l : Layout) (pc : Address) (b : Cpu) :
    let t := sendNode l pc b
    t.rip = childPC pc .addNode ∧ t.ms = b.ms ∧
    t.regs.rdi = l.workspace.base ∧ t.regs.rsi = l.output.base ∧ t.regs.rdx = l.record.base ∧
    t.regs.rsp = b.regs.rsp - 8#64 ∧ platformState t = platformState b ∧
    t.mem = b.mem.writeSize .q (b.regs.rsp-8#64) (sitePC pc 31) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl⟩
  apply platform_of_node
  simp only [NodeAdd.X86_64.platformState,sendNode,Cpu.setRip,Cpu.push,Cpu.setReg,Cpu.writeMem]

private theorem link_effect {t : Cpu} (v : l.Valid) (h : HeaderEntry l s)
    (mem : t.mem = u.mem.writeSize .q l.childSP (sitePC s.rip 31))
    (sp : t.regs.rsp = l.childSP) :
    continuation t = sitePC s.rip 31 ∧
      ∀ a, ¬l.link.Contains a → t.mem.read a = u.mem.read a := by
  refine ⟨by rw [continuation,mem,sp,read_write_word],?_⟩
  intro a miss
  rw [mem]
  apply writeN_outside
  intro i hi eq
  apply miss
  rw [eq]
  exact offset_in (Layout.stack_partition v).2.1.1 (by rw [Layout.link,h.target]; exact hi)

theorem admit (post : DecodeResume l s u) (v : l.Valid) (h : HeaderEntry l s)
    (loan : ReturnLoad l s) (load : NodeLoad l g s) (zero : u.regs.rax = 0#64) :
    ∃ r t, Replay s.rip (continuation s) u (selectTrace s.rip ++ nodeTrace l s.rip) t ∧
      Admitted l g s t r := by
  obtain ⟨r,ok,pub⟩ := post.result.admit zero
  obtain ⟨path,cursor⟩ := post.branch v h loan
  rw [statusTarget,if_pos zero] at cursor
  have call := send_node (l := l) h.save cursor post.work post.record post.sp h.target load.valid
  have platform : platformState (tested s.rip u) = platformState u := rfl
  let b := tested s.rip u
  obtain ⟨pc,live,work,out,record,sp,plat,mem⟩ := send_spec l s.rip b
  have bp : b.regs.rsp - 8#64 = l.childSP := by
    have eq := Layout.savedSP l
    rw [h.target] at eq
    rw [show b.regs.rsp = l.saved.base from post.sp]
    exact eq
  rw [bp] at sp mem
  rw [show b.mem = u.mem from rfl] at mem
  obtain ⟨ret,away⟩ := link_effect v h mem sp
  exact ⟨r,_,path.append call,prepare post v h load ok pub pc (live.trans post.live) work out record sp ret
    (plat.trans (platform.trans post.platform)) away⟩

end Discv5.OnAddNode.X86_64
