import ImportedProofs.Discv5OnHandshake.RecordBytes
import ImportedProofs.Discv5OnHandshake.X86_64Back
import ImportedProofs.Discv5OnAddNode.X86_64Invocation
import ImportedProofs.Discv5PacketEncode.X86_64Platform

namespace Discv5.OnHandshake.X86_64
open X86 Discv5.Baseline
open Discv5.ENRDecode.X86_64 (LinkLayout Deployment scratchCapacity)

open SendMessage (Layout Within)
open OnMessagePacket (childArea callSP)
open PacketEncode.X86_64 (fixedRegs)
open Crypto.X86_64 (byteView)
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

variable {base : Word} {l : Layout} {msg : SendMessage.Input} {q : Pointers}
  {i : Input} {u : Cpu} {mode : LinkLayout}

theorem record_args (site : AtChild base l q .decode u) (work : q.work = l.scratch.base) :
    u.regs.get .rdi = (embedded l).base ∧
    u.regs.get .rsi = (arena l).base ∧
    u.regs.get .rdx = (publication l).base := by
  have a := site.args.2
  simp only [Arguments,actual,Port.arguments,List.length_cons,List.length_nil,
    List.take_succ_cons,List.take_zero,List.map_cons,List.map_nil,List.cons.injEq,
    Option.some.injEq,and_true,work] at a
  exact a

def deployment (l : Layout) (base : Word) (mode : LinkLayout) : Deployment mode :=
  ⟨childPC base (targetChild .decode),embedded l,arena l,(publication l).base,callSP l⟩

theorem record_link (v : l.Valid msg) :
    Within (Crypto.Baseline.Region.mk (callSP l) 8) l.stack ∧
    (childArea (callSP l) 1920).Disjoint ⟨callSP l,8⟩ := by
  have room := (record_areas v 1920 (by decide)).room
  have low := v.stackRoom
  have hi := v.stackTop
  have fit := OnMessagePacket.save_depth l
  have depth : 56 ≤ OnMessagePacket.saveDepth l := by
    cases hp : l.isa <;> simp [OnMessagePacket.saveDepth,hp]
  have bottom : l.stack.base.toNat = l.sp.toNat - l.depth :=
    OnMessagePacket.lower_stack v (Nat.le_refl _)
  have bytes : l.stack.bytes = l.depth + l.linkBytes := rfl
  have top : (callSP l).toNat = l.sp.toNat - (OnMessagePacket.saveDepth l + l.linkBytes) :=
    OnMessagePacket.lower_stack v fit
  have child : (childArea (callSP l) 1920).base.toNat = (callSP l).toNat - 1920 := by
    change (callSP l - 1920#64).toNat = _
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact room)]
    rfl
  refine ⟨⟨?_,?_⟩,?_⟩
  · change (callSP l).toNat + 8 ≤ 2^64
    omega
  · intro a hit
    change (callSP l).toNat ≤ a.toNat ∧ a.toNat < (callSP l).toNat + 8 at hit
    unfold Crypto.Baseline.Region.Contains
    omega
  · intro a hit
    have lo : (callSP l).toNat ≤ a.toNat := hit.2.1
    have endPos : a.toNat < (childArea (callSP l) 1920).base.toNat + 1920 := hit.1.2
    omega

theorem storage (v : l.Valid msg) (sp : (callSP l).toNat % 16 = 8)
    (code : ∀ a, (deployment l base mode).resident a → ¬l.scratch.Contains a ∧ ¬l.stack.Contains a) :
    (deployment l base mode).Storage := by
  let d := deployment l base mode
  have regions := record_areas v 1920 (by decide)
  obtain ⟨link,apartLink⟩ := record_link v
  have nested := regions.stack
  refine ⟨regions.record.1,regions.scratch.1,?_,regions.output.1,regions.room,regions.stack.1,
    link.1,regions.align.1,regions.align.2.1,regions.align.2.2,sp,?_,regions.scratchOutput,
    regions.scratchStack,regions.outputStack⟩
  · change 8 ≤ 10240; decide
  · intro a owned shared
    change d.scratch.Contains a ∨ d.out.Contains a ∨ d.stack.Contains a at owned
    change d.resident a ∨ d.encoded.Contains a ∨ d.link.Contains a at shared
    rcases shared with pc | record | atLink
    · obtain ⟨work,below⟩ := code a pc
      rcases owned with scratch | output | st
      · exact work (regions.scratch.2 a scratch)
      · exact work (regions.output.2 a output)
      · exact below (nested.2 a st)
    · rcases owned with scratch | output | st
      · exact regions.recordScratch a ⟨record,scratch⟩
      · exact regions.recordOutput a ⟨record,output⟩
      · exact regions.recordStack a ⟨record,st⟩
    · rcases owned with scratch | output | st
      · exact v.stackScratch a ⟨link.2 _ atLink,regions.scratch.2 _ scratch⟩
      · exact v.stackScratch a ⟨link.2 _ atLink,regions.output.2 _ output⟩
      · exact apartLink a ⟨st,atLink⟩

theorem decoder_buffers (site : AtChild base l q .decode u) (v : l.Valid msg)
    (work : q.work = l.scratch.base) (dec : Decoded i)
    (rawAt : EmbeddedAt l i (byteView u.mem))
    (header : (byteView u.mem).read64 (arena l).base = 10240)
    (code : ∀ a, (deployment l base mode).resident a → ¬l.scratch.Contains a ∧ ¬l.stack.Contains a) :
    let d := deployment l base mode
    d.Storage ∧ u.regs.get .rdi = d.encoded.base ∧ u.regs.get .rsi = d.scratch.base ∧
      u.regs.get .rdx = d.output ∧ u.regs.get .rsp = d.sp ∧ u.flags.df = false ∧
      scratchCapacity u = d.scratch.bytes ∧ Rlp.Layout.ByteListAt u.mem.read d.encoded 24 i.record := by
  obtain ⟨arg1,arg2,arg3⟩ := record_args site work
  refine ⟨storage v site.aligned code,arg1,arg2,arg3,site.sp,site.forward,?_,rawAt.byteList v dec⟩
  rw [scratchCapacity,arg2]
  change (u.mem.readSize .q (arena l).base).toNat = 10240
  have h : u.mem.readSize .q (arena l).base = 10240 := by
    rw [Crypto.X86_64.byteView_read64]; exact header
  rw [h]; rfl

end Discv5.OnHandshake.X86_64
