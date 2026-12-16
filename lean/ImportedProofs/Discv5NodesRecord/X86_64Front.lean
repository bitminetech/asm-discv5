import ImportedProofs.Discv5NodesRecord.X86_64Stable
import Proofs.Discv5NodesRecordX86_64Skip
import Proofs.Discv5NodesRecordX86_64Large
import Equal.Discv5CopyX86_64

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open X86
open Discv5.NodeAdd.X86_64 (Access continuation Grants Readable Writable Executable Nonvolatile)
open Crypto.X86_64 (platformState)
open Discv5.ENRDecode.X86_64 (LinkLayout Invocation SerialResult Observation instructionBudget)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

/-- A list descriptor certified by the parser, its accessible bytes, and
    the loader grants for the copy and authenticated decoder. -/
structure FrontLoad {l : Layout} (d : Descriptor l) (s : Cpu) (mode : LinkLayout) where
  valid : l.Valid
  header : HeaderEntry l s
  input : WireBytes d s.mem.read
  short : canonical (sitePC s.rip 21) = true
  length : s.mem.readSize .q (l.item.base+16#64) = d.length
  offset : s.mem.readSize .q (l.item.base+8#64) = BitVec.ofNat 64 d.payload
  text : (callerCode s).Disjoint l.workspace
  textStack : (callerCode s).Disjoint l.stack
  textState : (callerCode s).Disjoint l.stateRegion
  copyValid : canonical (childPC s.rip .copy) = true
  decodeValid : canonical (childPC s.rip .decode) = true
  copyGrants : Copy.X86_64.Grants
  copy : CopyLoad l copyGrants s
  decoder : DecodeLoad l s (deployment l s mode)
  returnSite : ReturnLoad l s

variable {l : Layout} {d : Descriptor l} {s : Cpu} {mode : LinkLayout}

/-- Retired wrapper segments stop at the actual linked child, then resume
    from the callee's machine state. A copied record is never assumed. -/
structure Front (e : FrontLoad d s mode) (bytes : List Copy.X86_64.Observation) (events : List Observation)
    (u : Cpu) where
  a : Cpu
  b : Cpu
  start : Cpu
  activation : start = invoke l s.rip b
  small : d.wire.size ≤ 300
  before : Replay s.rip (continuation s) s (arriveTrace d s) a
  copySite : CopySite d s a
  copyEntry : Copy.X86_64.Entry e.copyGrants a
  copied : Copy.X86_64.Completed a b bytes
  copyCount : bytes.length = Target.x86_64.copySteps d.wire.size
  next : Replay s.rip (continuation s) b (invokeTrace l s.rip) start
  decodeSite : DecodeSite d s start
  decoder : Invocation (deployment l s mode)
  cpuAt : decoder.cpu = start
  offset : decoder.off = 24
  wire : decoder.wire = d.wire
  authorities : decoder.caller = e.decoder.caller ∧ decoder.point = e.decoder.point ∧ decoder.verify = e.decoder.verify
  ran : decoder.Completed events u
  done : SerialResult (deployment l s mode).scope start u d.wire events
  resumed : DecodeResume d s u

theorem front (e : FrontLoad d s mode) (small : d.wire.size ≤ 300) :
    ∃ bytes events u, Nonempty (Front e bytes events u) := by
  obtain ⟨a,b,start,bytes,activation,before,copySite,ready,copied,count,next,site⟩ :=
    prelude X86_64.discv5_copy.equal e.valid e.header small e.short e.length e.offset
      e.input e.text e.textStack e.copyValid e.decodeValid e.copy
  obtain ⟨decoder,u,events,cpuAt,off,wire,auth,path,done,resume⟩ :=
    decoder_run site e.valid e.header small e.decoder
  exact ⟨bytes,events,u,⟨⟨a,b,start,activation,small,before,copySite,ready,copied,count,next,site,
    decoder,cpuAt,off,wire,auth,path,done,resume⟩⟩⟩

end Discv5.NodesRecord.X86_64
