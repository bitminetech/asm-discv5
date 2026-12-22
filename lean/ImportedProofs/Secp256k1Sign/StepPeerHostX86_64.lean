import ImportedProofs.Secp256k1Sign.StepPeerData
import ImportedProofs.Secp256k1Sign.StepPacketResumeX86_64
import Equal.Discv5OnAddNodeX86_64

namespace Discv5.OnAddNode.X86_64
open Discv5.Baseline
open X86
open Discv5.NodeAdd.X86_64 (Access continuation Grants Readable Writable Executable Nonvolatile)
open Crypto.X86_64 (platformState)
open Discv5.ENRDecode.X86_64 (LinkLayout Invocation SerialResult Observation instructionBudget)


set_option maxRecDepth 48000
set_option maxHeartbeats 4900000

/-- Host mappings and frame resources for the node admission handler. -/
structure StepHost (l : Layout) (s : Cpu) (mode : LinkLayout) where
  valid : l.Valid
  save : SaveEntry s
  target : l.target = .x86_64
  sp : s.regs.rsp = l.sp
  canonicalExit : canonical (sitePC s.rip 31) = true
  canonicalReturn : canonical (continuation s) = true
  linkExtent : s.regs.rsp.toNat + 8 ≤ 2^64
  text : (callerCode s).Disjoint l.workspace
  textStack : (callerCode s).Disjoint l.stack
  textState : (callerCode s).Disjoint l.stateRegion
  copyValid : canonical (childPC s.rip .copy) = true
  decodeValid : canonical (childPC s.rip .decode) = true
  grants : Grants
  code : Executable grants (callerCode s)
  event : Readable grants l.event
  link : Readable grants ⟨s.regs.rsp,8⟩
  linkApart : ∀ i < 8, ¬l.stack.Contains (s.regs.rsp + BitVec.ofNat 64 i)
  workspace : Writable grants l.workspace
  copyGrants : Copy.X86_64.Grants
  copy : CopyLoad l copyGrants s
  decoder : DecodeLoad l s (deployment l s mode)
  node : NodeLoad l grants s
  returnSite : ReturnLoad l s

variable {l : Layout} {s : Cpu} {mode : LinkLayout}
variable {buf : OnDatagram.Buffers} {size : Nat} {linkMode : Step.X86_64.LinkLayout}
  {origin : Address}

def StepHost.entry (h : StepHost l s mode)
    (entered : Step.X86_64.Entered linkMode origin buf (.addNode l.wire) size s)
    (scratch : buf.scratch = l.workspace.base) (ptr : buf.event = l.event.base) :
    Entry l s mode := by
  obtain ⟨event,_,len,data⟩ := entered.data.peer_data ptr
  have work := entered.work.trans scratch
  exact ⟨h.valid,
    ⟨h.save, h.target, h.sp, work, event, len, h.canonicalExit, h.canonicalReturn, h.linkExtent⟩,
    data,
    h.text,
    h.textStack,
    h.textState,
    h.copyValid,
    h.decodeValid,
    h.grants,
    h.code,
    h.event,
    h.link,
    h.linkApart,
    h.workspace,
    h.copyGrants,
    h.copy,
    h.decoder,
    h.node,
    h.returnSite⟩

end Discv5.OnAddNode.X86_64
