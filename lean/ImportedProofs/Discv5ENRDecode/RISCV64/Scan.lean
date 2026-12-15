import ImportedProofs.Discv5ENRDecode.RISCV64.ReadSequence
import ImportedProofs.Discv5ENRDecode.RISCV64.WalkReject

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000



open Crypto.Reference (ByteList)
open Rlp.Reference (Record recordAt WellFormed)
open Portable (sequenceShape acceptedPrefix)

variable {linked : LinkedImage} {s u v : CPU} {size : Nat} {input : ByteList} {rows : Array Record}


variable {value key : Record} {site n : Nat} {t : CPU}

variable {layout : TranslatedMemory} {ram : Addr → Prop} {m start out mid : RegisterMachine}
  {src dst : Addr} {peers left right : List (Option (PeerWrite layout ram))}
  {p q : Plan}

variable {placement : CopyLayout} {slot i j : Nat} {mask : Addr} {a : Action}

variable {prev : Option Record} {flags : Addr}

noncomputable def scanScript (linked : LinkedImage) (s : CPU) (input : ByteList) (rows : Array Record) :=
  sequenceScript linked s input rows ++
    ([Segment.parent (plan222 linked s)] ++ walkScript linked s input rows 3 0 none)

theorem ScanState.scan (state : ScanState linked s input rows u)
    (env : ScanHost layout ram linked start s input size placement) (here : Live layout ram start s m u)
    (parsed : Discv5.RLPDecode.reference .enr input.bytes = .ok rows)
    (shape : sequenceShape input.bytes rows) (small : input.bytes.size ≤ 300)
    (pc : u.pc = linkedAddress linked + 214#64) (seq : SequenceArgs s u input rows)
    (time : peers.length = ticks (scanScript linked s input rows)) :
    ∃ out v result, ScanPath layout ram linked start s m peers (scanScript linked s input rows) out v ∧
      ScanState linked s input rows v ∧
      PairWalk s input rows 3 0 0 none (scanMemory s input rows u.mem) v.mem (v.reg 25#5) result ∧
      v.pc = (if result then linkedAddress linked + 842#64 else linkedAddress linked + 1004#64) ∧
      peers.length ≤ 1112771 := by
  have wf := (Discv5.RLPDecode.canonical_table parsed).1
  rw [scanScript] at time
  obtain ⟨l,rest,rfl,hl,hr⟩ := split_script peers _ _ time
  obtain ⟨a,b,rfl,ha,hb⟩ := split_script rest _ _ hr
  obtain ⟨mid, t, first, ready, mem, next, val⟩ := state.read_sequence env here wf shape pc seq hl
  obtain ⟨atLoop, w, second, walking, beginAt, write⟩ := ready.start_scan env first.live shape next val ha
  obtain ⟨out, v, result, last, final, path, dest, bound⟩ :=
    walk_pairs beginAt walking env second.live wf parsed small hb
  rw [write, mem] at path
  refine ⟨_, _, _, first.append (second.append last), final, path, dest, ?_⟩
  have count := state.reading.data.count
  have width : seqLen rows ≤ 8 := shape.2.1
  rw [List.length_append, List.length_append, hl, ha, single_parent]
  have seqTime : ticks (sequenceScript linked s input rows) = 3 + (7 * seqLen rows + 4) := by
    simp [sequenceScript, ticks, Segment.steps, enterPlan, Plan.join, plan214]
  rw [seqTime, show (plan222 linked s).steps = 5 from rfl]
  omega

end Discv5.ENRDecode.RISCV64
