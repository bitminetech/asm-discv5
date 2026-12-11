import Models.Discv5NodeAddRISCV64Replay
import Models.Discv5IPFitsRISCV64Native

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine Encoding)

set_option maxRecDepth 50000
set_option maxHeartbeats 8000000

def nativeExpand : instruction → Option ExecutionResult
  | .C_ADDI4SPN (dst, imm) => some (execute_C_ADDI4SPN dst imm)
  | .C_SD (offset, base, src) => some (execute_C_SD offset base src)
  | .C_SW (offset, base, src) => some (execute_C_SW offset base src)
  | i => Discv5.IPFits.RISCV64.nativeExpand i

def nativeExecute (i : instruction) : SailM ExecutionResult :=
  match nativeExpand i with
  | some (.ExecuteAs scalar) => Discv5.IPFits.RISCV64.nativeScalar scalar
  | _ => Discv5.IPFits.RISCV64.nativeScalar i

def nativeRetireDecoded (width : Nat) (i : instruction) : SailM Bool := do
  let pc ← get_arch_pc ()
  set_next_pc (pc + BitVec.ofNat 64 width)
  match ← nativeExecute i with
  | .Retire_Success () =>
    tick_pc ()
    pure true
  | _ => pure false

def convertEncoding : Discv5.LoadBE.RISCV64.Encoding → Encoding
  | .compressed word => .compressed word
  | .base word => .base word

theorem converted_fetch (encoding : Discv5.LoadBE.RISCV64.Encoding) :
    (convertEncoding encoding).fetchResult = encoding.fetchResult := by cases encoding <;> rfl

theorem converted_decode (encoding : Discv5.LoadBE.RISCV64.Encoding) :
    (convertEncoding encoding).decode = encoding.decode := by cases encoding <;> rfl

theorem converted_width (encoding : Discv5.LoadBE.RISCV64.Encoding) :
    (convertEncoding encoding).width = encoding.width := by cases encoding <;> rfl

theorem caller_native_retire {site : Discv5.LogDistance.RISCV64.Site}
    (member : site ∈ Discv5.NodeAdd.RISCV64.sites) :
    Discv5.NodeAdd.RISCV64.retireDecoded site.encoding.width site.instr =
      nativeRetireDecoded site.encoding.width site.instr := by
  simp only [Discv5.NodeAdd.RISCV64.sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem endpoint_native_retire {site : Discv5.LoadBE.RISCV64.Site}
    (member : site ∈ Discv5.ENREndpoint.RISCV64.sites) :
    Discv5.ENREndpoint.RISCV64.retireDecoded site.encoding.width site.instr =
      nativeRetireDecoded site.encoding.width site.instr := by
  simp only [Discv5.ENREndpoint.RISCV64.sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem equal_native_retire {site : Discv5.LoadBE.RISCV64.Site}
    (member : site ∈ Discv5.Model.ByteEqual.RISCV64.sites) :
    Discv5.Model.ByteEqual.RISCV64.retireDecoded site.encoding.width site.instr =
      nativeRetireDecoded site.encoding.width site.instr := by
  simp only [Discv5.Model.ByteEqual.RISCV64.sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem find_native_retire {site : Discv5.LogDistance.RISCV64.Site}
    (member : site ∈ Discv5.NodeFind.RISCV64.sites) :
    Discv5.NodeFind.RISCV64.retireDecoded site.encoding.width site.instr =
      nativeRetireDecoded site.encoding.width site.instr := by
  simp only [Discv5.NodeFind.RISCV64.sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem fits_native_retire {site : Discv5.LogDistance.RISCV64.Site}
    (member : site ∈ Discv5.IPFits.RISCV64.sites) :
    Discv5.IPFits.RISCV64.retireDecoded site.encoding.width site.instr =
      nativeRetireDecoded site.encoding.width site.instr := by
  simp only [Discv5.IPFits.RISCV64.sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem lan_native_retire {site : Discv5.LoadBE.RISCV64.Site}
    (member : site ∈ Discv5.IPLAN.RISCV64.sites) :
    Discv5.IPLAN.RISCV64.retireDecoded site.encoding.width site.instr =
      nativeRetireDecoded site.encoding.width site.instr := by
  simp only [Discv5.IPLAN.RISCV64.sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem prefix_native_retire {site : Discv5.LoadBE.RISCV64.Site}
    (member : site ∈ Discv5.Model.PrefixEqual.RISCV64.sites) :
    Discv5.Model.PrefixEqual.RISCV64.retireDecoded site.encoding.width site.instr =
      nativeRetireDecoded site.encoding.width site.instr := by
  simp only [Discv5.Model.PrefixEqual.RISCV64.sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem bucket_native_retire {site : Discv5.LogDistance.RISCV64.Site}
    (member : site ∈ Discv5.Bucket.RISCV64.sites) :
    Discv5.Bucket.RISCV64.retireDecoded site.encoding.width site.instr =
      nativeRetireDecoded site.encoding.width site.instr := by
  simp only [Discv5.Bucket.RISCV64.sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem distance_native_retire {site : Discv5.LogDistance.RISCV64.Site}
    (member : site ∈ Discv5.LogDistance.RISCV64.sites) :
    Discv5.LogDistance.RISCV64.retireDecoded site.encoding.width site.instr =
      nativeRetireDecoded site.encoding.width site.instr := by
  simp only [Discv5.LogDistance.RISCV64.sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem count_native_retire {site : Discv5.LoadBE.RISCV64.Site}
    (member : site ∈ Discv5.Model.NodeCount.RISCV64.sites) :
    Discv5.Model.NodeCount.RISCV64.retireDecoded site.encoding.width site.instr =
      nativeRetireDecoded site.encoding.width site.instr := by
  simp only [Discv5.Model.NodeCount.RISCV64.sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem zero_native_retire {site : Discv5.LoadBE.RISCV64.Site}
    (member : site ∈ Discv5.Zero.RISCV64.sites) :
    Discv5.StoreBE.RISCV64.retireDecoded site.encoding.width site.instr =
      nativeRetireDecoded site.encoding.width site.instr := by
  simp only [Discv5.Zero.RISCV64.sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem copy_native_retire {site : Discv5.LoadBE.RISCV64.Site}
    (member : site ∈ Discv5.Copy.RISCV64.sites) :
    Discv5.Copy.RISCV64.retireDecoded site.encoding.width site.instr =
      nativeRetireDecoded site.encoding.width site.instr := by
  simp only [Discv5.Copy.RISCV64.sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end Discv5.NodeAdd.RISCV64
