import ImportedProofs.Discv5OnAddNode.X86_64Route

namespace Discv5.OnAddNode.X86_64
open Discv5.Baseline
open X86
open Discv5.NodeAdd.X86_64 (Access continuation Grants Readable Writable Executable Nonvolatile)
open Crypto.X86_64 (platformState)
open Discv5.ENRDecode.X86_64 (LinkLayout Invocation SerialResult Observation instructionBudget)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

/-- External caller and loader grants. The event length and accessible extents
    are checked independently. The ABI stack and borrowed data remain private
    through return. Code and data grants are stable for this entire call. -/
structure Entry (l : Layout) (s : Cpu) (mode : LinkLayout) where
  valid : l.Valid
  header : HeaderEntry l s
  input : EventBytes l s.mem.read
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

/-- Retired wrapper segments stop at the actual linked child, then resume
    from the callee's machine state. A copied record is never assumed. -/
structure Front (e : Entry l s mode) (bytes : List Copy.X86_64.Observation) (events : List Observation)
    (u : Cpu) where
  a : Cpu
  b : Cpu
  start : Cpu
  setup : a = handoff l s.rip (checked l s)
  activation : start = invoke l s.rip b
  small : l.wire.size ≤ 300
  before : Replay s.rip (continuation s) s (prefixTrace l s ++ prepareTrace l s.rip l.saved.base) a
  copySite : CopySite l s a
  copyEntry : Copy.X86_64.Entry e.copyGrants a
  copied : Copy.X86_64.Completed a b bytes
  copyCount : bytes.length = Target.x86_64.copySteps l.wire.size
  next : Replay s.rip (continuation s) b (invokeTrace l s.rip) start
  decodeSite : DecodeSite l s start
  decoder : Invocation (deployment l s mode)
  cpuAt : decoder.cpu = start
  offset : decoder.off = 24
  wire : decoder.wire = l.wire
  authorities : decoder.caller = e.decoder.caller ∧ decoder.point = e.decoder.point ∧ decoder.verify = e.decoder.verify
  ran : decoder.Completed events u
  done : SerialResult (deployment l s mode).scope start u l.wire events
  resumed : DecodeResume l s u

theorem front (e : Entry l s mode) (small : l.wire.size ≤ 300) :
    ∃ bytes events u, Nonempty (Front e bytes events u) := by
  obtain ⟨a,b,start,bytes,setup,activation,before,copySite,ready,copied,count,next,site⟩ :=
    prelude X86_64.discv5_copy.equal e.valid e.header small e.input e.text e.textStack e.copyValid e.decodeValid e.copy
  obtain ⟨decoder,u,events,cpuAt,off,wire,auth,path,done,resume⟩ :=
    decoder_run site e.valid e.header small e.decoder
  exact ⟨bytes,events,u,⟨⟨a,b,start,setup,activation,small,before,copySite,ready,copied,count,next,site,
    decoder,cpuAt,off,wire,auth,path,done,resume⟩⟩⟩

end Discv5.OnAddNode.X86_64
