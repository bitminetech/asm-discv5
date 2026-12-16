import ImportedProofs.Discv5NodesRecord.DecoderLayout
import Proofs.Discv5NodesRecordX86_64Prelude
import Requirements.Discv5ENRDecodeX86_64

namespace Discv5.NodesRecord.X86_64

open Discv5.OnAddNode (RecordAt extent apart opposite word_at window_base Target observeBytes observe_succ word64)
open Discv5.OnAddNode.X86_64 (load64)
open X86 Discv5.Baseline
open Discv5.ENRDecode.X86_64 (LinkLayout Deployment scratchCapacity)

def deployment (l : Layout) (s : Cpu) (mode : LinkLayout) : Deployment mode :=
  ⟨childPC s.rip .decode,extent l.record,extent l.decoder,l.output.base,l.childSP⟩

variable {l : Layout} {desc : Descriptor l} {s u : Cpu} {mode : LinkLayout}

theorem stack_shape (target : l.target = .x86_64) :
    (deployment l s mode).stack = extent l.childStack := by
  rw [Layout.childStack,target]; rfl

theorem link_shape (target : l.target = .x86_64) :
    (deployment l s mode).link = extent l.link := by
  rw [Layout.link,target]; rfl

theorem storage (v : l.Valid) (target : l.target = .x86_64)
    (code : ∀ a, (deployment l s mode).resident a → ¬l.workspace.Contains a ∧ ¬l.stack.Contains a) :
    (deployment l s mode).Storage := by
  let d := deployment l s mode
  have regions := decoder_regions v
  have stack : d.stack = extent l.childStack := stack_shape target
  have ret : d.link = extent l.link := link_shape target
  have bound := Layout.stack_partition v
  have align := Layout.aligned v
  have room := regions.room
  rw [target] at room
  have link := bound.2.1
  have nested := bound.2.2.1
  have apartLink := bound.2.2.2.2.1
  have sp := Layout.child_alignment v
  rw [target] at sp
  refine ⟨regions.record,regions.scratch,?_,regions.output,room,?_,?_,align.2.2.1,align.2.2.2.2.1,align.1,sp,
    ?_,regions.scratchOutput,?_,?_⟩
  · change 8 ≤ 10240; decide
  · rw [stack_shape target]; exact regions.stack
  · rw [link_shape target]; exact link.1
  · intro a owned shared
    change d.scratch.Contains a ∨ d.out.Contains a ∨ d.stack.Contains a at owned
    change d.resident a ∨ d.encoded.Contains a ∨ d.link.Contains a at shared
    rw [stack] at owned
    rw [ret] at shared
    rcases shared with pc | record | atLink
    · obtain ⟨work,below⟩ := code a pc
      rcases owned with scratch | output | st
      · exact work ((Layout.decoder_inside v).2 a scratch)
      · exact work ((Layout.output_inside v).2 a output)
      · exact below (nested.2 a st)
    · rcases owned with scratch | output | st
      · exact regions.recordScratch a ⟨record,scratch⟩
      · exact regions.recordOutput a ⟨record,output⟩
      · exact regions.recordStack a ⟨record,st⟩
    · rcases owned with scratch | output | st
      · exact Layout.decoder_link v a scratch atLink
      · exact v.workspaceStack a ((Layout.output_inside v).2 a output) (link.2 a atLink)
      · exact apartLink a st atLink
  · rw [stack_shape target]; exact regions.scratchStack
  · rw [stack_shape target]; exact regions.outputStack

theorem decoder_buffers (site : DecodeSite desc s u) (v : l.Valid) (h : HeaderEntry l s)
    (small : desc.wire.size ≤ 300) (clear : s.flags.df = false)
    (code : ∀ a, (deployment l s mode).resident a → ¬l.workspace.Contains a ∧ ¬l.stack.Contains a) :
    let d := deployment l s mode
    d.Storage ∧ u.regs.get .rdi = d.encoded.base ∧ u.regs.get .rsi = d.scratch.base ∧
      u.regs.get .rdx = d.output ∧ u.regs.get .rsp = d.sp ∧ u.flags.df = false ∧
      scratchCapacity u = d.scratch.bytes ∧ Rlp.Layout.ByteListAt u.mem.read d.encoded 24 desc.wire := by
  have df := congrArg (fun x => x.2.2.1) site.platform
  refine ⟨storage v h.target code,site.input,site.scratch,site.output,site.sp,df.trans clear,?_,
    byte_list (desc := desc) v small site.bytes⟩
  rw [scratchCapacity,show u.regs.get .rsi = l.decoder.base from site.scratch,site.capacity]
  rfl

end Discv5.NodesRecord.X86_64
