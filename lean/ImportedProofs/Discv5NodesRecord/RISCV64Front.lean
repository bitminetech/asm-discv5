import ImportedProofs.Discv5NodesRecord.RISCV64Stable
import Proofs.Discv5NodesRecordRISCV64Skip
import Proofs.Discv5NodesRecordRISCV64Large
import Equal.Discv5CopyRISCV64

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view stack Access OrdinaryWordWrite savedGpr)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.ENRDecode.RISCV64 (Lane LinkedImage Finished Trace decoderBound)
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

/-- A list descriptor certified by the parser, its accessible bytes, and
    the loader grants for the copy and authenticated decoder. -/
structure FrontLoad {l : Layout} (d : Descriptor l) (p : Placement) (base : Address) (s : Machine) (linked : LinkedImage) where
  valid : l.Valid
  header : HeaderEntry l p s base
  input : WireBytes d (view p s).byteAt
  length : mappedBytes (view p s) (l.item.base+16#64) 8 = d.length
  offset : mappedBytes (view p s) (l.item.base+8#64) 8 = BitVec.ofNat 64 d.payload
  itemApart : ∀ a b, l.item.Contains a → l.record.Contains b → p.physical a ≠ p.physical b
  stackApart : ∀ a b, l.message.Contains a → (stack s).Contains b → p.physical a ≠ p.physical b
  contiguous : ∀ off, off+8 ≤ 24 → off%8 = 0 → Contiguous p (slot l off)
  write : ∀ t, Live p s t → ∀ off, off+8 ≤ 24 → off%8 = 0 →
    OrdinaryWordWrite t (slot l off) (p.physical (slot l off))
  copy : CopyLoad l p s base
  scratch : ScratchLoan l p s base
  decoder : DecodeLoad l p base s linked
  returnSite : ReturnLoad l p base s

variable {l : Layout} {d : Descriptor l} {p : Placement} {base : Address} {s : Machine} {linked : LinkedImage}

/-- Retired wrapper segments stop at the actual linked child, then resume
    from the callee's machine state. A copied record is never assumed. -/
structure Front (e : FrontLoad d p base s linked) (bytes : List Copy.RISCV64.Access) (events : Trace)
    (u : Machine) where
  a : Machine
  b : Machine
  start : Machine
  activation : start = invoke l p base b
  small : d.wire.size ≤ 300
  before : BodyReplay base (link s) s (arriveTrace d s base) a
  copySite : CopySite d p base s a
  copyEntry : Copy.RISCV64.Entry (copyPlacement p) (childPC base .copy) a
  copied : Copy.RISCV64.Call (childPC base .copy) a b bytes
  copyCount : bytes.length = Target.riscv64.copySteps d.wire.size
  next : BodyReplay base (link s) b (invokeTrace l base) start
  decodeSite : DecodeSite d p base s start
  lane : Lane linked (recordList d) 10240
  cpu : CPU
  cpuAt : lane.start = start
  decodeEntry : Nonempty (ENRDecode.RISCV64.Entry lane)
  zeroSlot : lane.s.regs[0] = 0#64
  ram : lane.ram = decoderRAM l p
  idle : ∀ i, lane.env i = none
  mapping : Mapping d p base lane
  ran : lane.Scheduled 0 events u cpu
  done : Finished lane u cpu
  bound : events.steps ≤ decoderBound linked
  resumed : DecodeResume d p base s u

theorem front (e : FrontLoad d p base s linked) (small : d.wire.size ≤ 300) :
    ∃ bytes events u, Nonempty (Front e bytes events u) := by
  obtain ⟨a,b,start,bytes,activation,before,copySite,ready,copied,count,next,site⟩ :=
    prelude RISCV64.discv5_copy.equal small e.input e.length e.offset e.itemApart e.stackApart
      e.contiguous e.write e.copy e.scratch
  obtain ⟨lane,u,events,cpu,cpuAt,entry,zeroSlot,ram,idle,mapping,path,done,bound,resume⟩ :=
    decoder_run site e.valid e.header small e.decoder
  exact ⟨bytes,events,u,⟨⟨a,b,start,activation,small,before,copySite,ready,copied,count,next,site,
    lane,cpu,cpuAt,entry,zeroSlot,ram,idle,mapping,path,done,bound,resume⟩⟩⟩

end Discv5.NodesRecord.RISCV64
