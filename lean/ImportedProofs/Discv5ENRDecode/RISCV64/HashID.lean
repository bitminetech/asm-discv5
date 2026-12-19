import ImportedProofs.Discv5ENRDecode.RISCV64.HashEntry

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


namespace HashCall

open Crypto.Baseline (Region)
open Crypto.Reference (ByteList)
open Discv5.Hash.RISCV64
  (NativeEntry HashSchedule HashNativeRun HashReturn wrapperStack wrapperFrame hashReference hashMessage
    wrappedAddress hashObservations digestArgsBlock restoreBlock prefixBlock)
open Discv5.IDVerify.RISCV64
  (hashLayout hashPeer hashCallView hashCallMemory hashSetupSteps peerWindow peerWindow_length)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Discv5.Copy.RISCV64 (Placement)
open AES128GHASH.RV64 (octets)
variable {s u v t : CPU} {linked : LinkedImage} {input : ByteList} {size : Nat} {rows : Array Rlp.Reference.Record}
  {layout : TranslatedMemory} {ram : Addr → Prop} {m start out : RegisterMachine}
  {kind : Discv5.Hash.RISCV64.LinkedImage} {place : Placement}
  {env : Nat → Option (PeerWrite layout ram)} {tick : Nat}

open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Networking.Enr (Enr)
variable {which : Purpose} {n : Nat} {placement : CopyLayout} {key : ByteArray} {record : Enr}

theorem At.preimage (a : At linked s which n u) {data : ByteArray}
    (bytes : octets u.mem (which.src s) n = data.data.toList) : (hashMessage u).bytes = data := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  have content : (hashMessage u).bytes.data.toList = octets u.mem (u.reg 10) (u.reg 11).toNat := by
    apply List.ext_getElem
    · simp [hashMessage, Discv5.Hash.RISCV64.rawBytes, octets]
    · intro i hi hj
      simp [hashMessage, Discv5.Hash.RISCV64.rawBytes, octets]
  rw [content, a.count, a.src, bytes]

def nodeEntry (linked : LinkedImage) (u : CPU) :=
  callState linked 872 (Block.at860.out linked u)

def nodePlan (linked : LinkedImage) := plan860 linked +++ jalPlan linked 872

structure Identified (linked : LinkedImage) (s v t : CPU) (input : ByteList)
    (rows : Array Rlp.Reference.Record) (record : Enr) (key : ByteArray) : Prop where
  state : ScanState linked s input rows t
  pc : t.pc = linkedAddress linked + 876#64
  frame : AuthFrame s (pointEntry linked v) t
  count : (pointEntry linked v).mem = counted s v.mem record
  result : ∃ bytes, decompressKey key.data.toList = some bytes ∧
    octets t.mem (s.reg 12) 32 = (keccak256 ⟨bytes.toArray⟩).toList

theorem Mapping.node (map : Mapping layout ram place linked start s .nodeID 64)
    (host : ScanHost layout ram linked start s input size placement)
    (image : Image linked s) (stage : PointOutcome linked s v u input size rows record key)
    (here : Live layout ram start s m u) (pc : u.pc = linkedAddress linked + 860#64)
    (bytes : List UInt8) (ok : decompressKey key.data.toList = some bytes)
    (data : octets u.mem (s.reg 11 + 376#64) 64 = bytes)
    (pre : List (Option (PeerWrite layout ram))) (time : pre.length = 5)
    (env : Nat → Option (PeerWrite layout ram)) (tick : Nat) :
    ∃ ready out events t, NativeLocal layout ram linked m pre (nodePlan linked).obs ready ∧
      At linked s .nodeID 64 (nodeEntry linked u) ∧
      Checked (binding linked) (nodeEntry linked u) env tick ready events out ∧
      Live layout ram start s out t ∧ Identified linked s v t input rows record key := by
  obtain ⟨path, st, mem, addr, link, src, len, dst, mode⟩ := stage.state.point_hash pc
  have a : At linked s .nodeID 64 (nodeEntry linked u) :=
    ⟨rfl, addr, link, st.reading.cursor.stack, src, len, dst, mode⟩
  have message : (hashMessage (nodeEntry linked u)).bytes = ⟨bytes.toArray⟩ := by
    apply a.preimage
    rw [nodeEntry, mem, Purpose.src, data, List.toList_toArray]
  obtain ⟨ready, first, entered⟩ := LocalRun.scheduled path host.platform here time
  obtain ⟨out, events, t, run, live, state, _, frame, returned, _, digest⟩ :=
    map.run host image a st entered env tick
  have keeps : AuthFrame s u (nodeEntry linked u) := by
    intro p _ _ _
    rw [nodeEntry, mem]
  rw [message, Purpose.dst] at digest
  refine ⟨ready, out, events, t, first, a, run, live, state, ?_, stage.frame.trans (keeps.trans frame),
    stage.countedAtCall, bytes, ok, digest⟩
  rw [returned, Purpose.site, resumePC, callPC, BitVec.add_assoc]; rfl

end HashCall

end Discv5.ENRDecode.RISCV64
