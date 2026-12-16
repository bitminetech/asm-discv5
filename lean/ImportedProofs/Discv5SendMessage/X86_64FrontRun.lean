import ImportedProofs.Discv5SendMessage.X86_64DrawRun

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}


structure FrontGrants (c : Context l i code) (initial : Cpu) : Prop extends DrawGrants c initial where
  copy : ∀ {s child}, Reach c initial child →
    FieldCall s child l .copy initial.rip 21 code →
    CopyHost l code c.bind.copy child
  lookup : ∀ {s child}, Reach c initial child →
    FieldCall s child l .find initial.rip 25 code →
    FindHost l code c.bind.lookup child

variable {c : Context l i code} {initial : Cpu}

theorem copy_segment (o : Origin c initial) (g : FrontGrants c initial) :
    ∃ s t es, Chain (Step c) [.body 13,.body 4,.random,.body 4,.copy] initial es t ∧
      Recorded c initial (ivLabels initial.rip l initial ++ copyLabels initial.rip l) es ∧
      Arrived c initial t ∧ Resumed l s t initial.rip 21 ∧ Front l i (byteView initial.mem) (byteView t.mem) := by
  obtain ⟨s,_,earlier,record,arrived,back,opened,iv⟩ := iv_segment o g.toDrawGrants
  obtain ⟨run,call,args⟩ := stage_source o.entry (arrived.cursor o back.pc back.running) o.v o.a (o.canonical .copy) back.live code
  have head := o.body (n := 4) run rfl
  have grant := g.copy (arrived.reach.extend (Chain.single head)) call
  obtain ⟨entry,t,events,done,ret,front,keep⟩ :=
    execute_copy o.v o.sep o.a o.input opened iv call args (direction arrived.resident.fields o.df) grant
  have step : Step c .copy _ (.copy events) t := .copy entry done.run
  have path := earlier.append (.next head (Chain.single step))
  have fields := (copy_fixed done).trans ((sendSource_platform _ _).trans arrived.resident.fields)
  exact ⟨s,t,_,path,record.append (.cons (.body (congrArg (sourceTrace initial.rip) back.live.sp.symm)) (.cons (.copy call args step) .nil)),
    ⟨⟨_,_,path⟩,fields,keep⟩,ret,front⟩

theorem find_segment (o : Origin c initial) (g : FrontGrants c initial) :
    ∃ s t es, Chain (Step c) [.body 13,.body 4,.random,.body 4,.copy,.body 4,.find] initial es t ∧
      Recorded c initial (ivLabels initial.rip l initial ++ copyLabels initial.rip l ++ findLabels initial.rip l) es ∧
      Arrived c initial t ∧ Resumed l s t initial.rip 25 ∧
      t.regs.rax = chosen l i ∧ Front l i (byteView initial.mem) (byteView t.mem) := by
  obtain ⟨_,s,_,earlier,record,arrived,back,front⟩ := copy_segment o g
  obtain ⟨run,call,args⟩ := stage_find o.entry (arrived.cursor o back.pc back.running) o.v o.a (o.canonical .find) back.live code
  have head := o.body (n := 4) run rfl
  have grant := g.lookup (arrived.reach.extend (Chain.single head)) call
  obtain ⟨entry,t,events,done,_,_,fixed,ret,value,after,keep⟩ :=
    execute_find o.v o.sep o.a o.input front call args (direction arrived.resident.fields o.df) grant
  have step : Step c .find _ (.find events) t := .find entry done
  have path := earlier.append (.next head (Chain.single step))
  have fields := fixed.trans (sendFind_platform _ _)
  exact ⟨s,t,_,path,record.append (.cons (.body (congrArg (findTrace initial.rip) back.live.sp.symm)) (.cons (.find call args front step) .nil)),
    ⟨⟨_,_,path⟩,arrived.resident.advance fields keep⟩,ret,value,after⟩

structure Located (c : Context l i code) (initial s : Cpu) : Prop where
  arrived : Arrived c initial s
  cur : Cursor initial (lookupPC i) s
  live : Live s l
  slot : s.regs.r12 = chosen l i
  front : Front l i (byteView initial.mem) (byteView s.mem)

theorem start_segment (o : Origin c initial) (g : FrontGrants c initial) :
    ∃ t es, Chain (Step c) (startBlocks l.isa) initial es t ∧
      Recorded c initial (frontLabels initial.rip l initial) es ∧ Located c initial t := by
  obtain ⟨_,s,_,earlier,record,arrived,back,value,front⟩ := find_segment o g
  have loaded := arrived.resident.loaded o.entry o.image
  obtain ⟨run,cur,live,slot,after⟩ := select_slot o.entry loaded (o.returns 46) o.v back value front
  have step := o.body (n := 3) run rfl
  have path := earlier.append (Chain.single step)
  rw [o.a]
  exact ⟨_,_,path,record.append (.cons (.body rfl) .nil),
    ⟨⟨_,_,path⟩,arrived.resident.unchanged (selectSlot_platform _ _) rfl⟩,
    cur,live,slot,after⟩

end Discv5.SendMessage.X86_64
