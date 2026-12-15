import ImportedProofs.Discv5OnAddNode.RISCV64Route

namespace Discv5.OnAddNode.RISCV64
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view Access OrdinaryWordWrite savedGpr)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.ENRDecode.RISCV64 (Lane LinkedImage Finished Trace decoderBound)
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

/-- External caller and loader grants. The event length and accessible extents
    are checked independently. The ABI stack and borrowed data remain private
    through return. Code and data grants are stable for this entire call. -/
structure Entry (l : Layout) (p : Placement) (base : Address) (s : Machine) (linked : LinkedImage) where
  valid : l.Valid
  header : HeaderEntry l p s base
  input : EventBytes l (view p s).byteAt
  contiguous : ∀ off, off+8 ≤ 24 → off%8 = 0 → Contiguous p (slot l off)
  write : ∀ t, Live p s t → ∀ off, off+8 ≤ 24 → off%8 = 0 →
    OrdinaryWordWrite t (slot l off) (p.physical (slot l off))
  copy : CopyLoad l p s base
  scratch : ScratchLoan l p s base
  decoder : DecodeLoad l p base s linked
  node : NodeLoad l p s base
  returnSite : ReturnLoad l p base s
  stateSeparate : ∀ a, l.stateRegion.Contains a → ∀ b, l.workspace.Contains b ∨ l.stack.Contains b →
    p.physical a ≠ p.physical b
  stateUnique : ∀ a b, l.stateRegion.Contains a → l.stateRegion.Contains b → p.physical a = p.physical b → a = b

variable {l : Layout} {p : Placement} {base : Address} {s : Machine} {linked : LinkedImage}

/-- Retired wrapper segments stop at the actual linked child, then resume
    from the callee's machine state. A copied record is never assumed. -/
structure Front (e : Entry l p base s linked) (bytes : List Copy.RISCV64.Access) (events : Trace)
    (u : Machine) where
  a : Machine
  b : Machine
  start : Machine
  setup : a = handoff l p base (checked l p s base)
  activation : start = invoke l p base b
  small : l.wire.size ≤ 300
  before : BodyReplay base (link s) s (prefixTrace l s base ++ prepareTrace l base) a
  copySite : CopySite l p base s a
  copyEntry : Copy.RISCV64.Entry (copyPlacement p) (childPC base .copy) a
  copied : Copy.RISCV64.Call (childPC base .copy) a b bytes
  copyCount : bytes.length = Target.riscv64.copySteps l.wire.size
  next : BodyReplay base (link s) b (invokeTrace l base) start
  decodeSite : DecodeSite l p base s start
  lane : Lane linked (recordList l) 10240
  cpu : CPU
  cpuAt : lane.start = start
  decodeEntry : Nonempty (ENRDecode.RISCV64.Entry lane)
  zeroSlot : lane.s.regs[0] = 0#64
  ram : lane.ram = decoderRAM l p
  idle : ∀ i, lane.env i = none
  mapping : Mapping l p base lane
  ran : lane.Scheduled 0 events u cpu
  done : Finished lane u cpu
  bound : events.steps ≤ decoderBound linked
  resumed : DecodeResume l p base s u

theorem front (e : Entry l p base s linked) (small : l.wire.size ≤ 300) :
    ∃ bytes events u, Nonempty (Front e bytes events u) := by
  obtain ⟨a,b,start,bytes,setup,activation,before,copySite,ready,copied,count,next,site⟩ :=
    prelude RISCV64.discv5_copy.equal small e.input e.contiguous e.write e.copy e.scratch
  obtain ⟨lane,u,events,cpu,cpuAt,entry,zeroSlot,ram,idle,mapping,path,done,bound,resume⟩ :=
    decoder_run site e.valid e.header small e.decoder
  exact ⟨bytes,events,u,⟨⟨a,b,start,setup,activation,small,before,copySite,ready,copied,count,next,site,
    lane,cpu,cpuAt,entry,zeroSlot,ram,idle,mapping,path,done,bound,resume⟩⟩⟩

end Discv5.OnAddNode.RISCV64
