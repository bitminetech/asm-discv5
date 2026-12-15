import ImportedProofs.Discv5ENRDecode.RISCV64.ScanSetup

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

def pairAction (input : ByteList) (rows : Array Record) (i : Nat) :=
  action input (recordAt rows i) (recordAt rows (i+1))

def publishMem (s : CPU) (m : Memory) (rows : Array Record) (i n : Nat) :=
  putPair m (pairBase s n) (recordAt rows i) (recordAt rows (i+1))

def publication (linked : LinkedImage) (s : CPU) (input : ByteList)
    (rows : Array Record) (i n : Nat) :=
  [.parent (pairPlan linked s n (i+1) (recordAt rows (i+1)))] ++
    fieldScript linked s input (recordAt rows i) (recordAt rows (i+1))

theorem publication_bound (linked : LinkedImage) (s : CPU) (input : ByteList)
    (rows : Array Record) (i n : Nat) : ticks (publication linked s input rows i n) ≤ 373 := by
  rw [publication, ticks_append, single_parent]
  exact Nat.add_le_add (pair_cost linked s n _ _) (field_bound linked s input _ _)

structure Published (linked : LinkedImage) (s u v : CPU) (input : ByteList)
    (rows : Array Record) (i n : Nat) (flags : Addr) : Prop where
  pc : v.pc = afterAction linked (pairAction input rows i)
  index : v.reg 23#5 = BitVec.ofNat 64 i
  count : v.reg 25#5 = BitVec.ofNat 64 n
  mask : v.reg 26#5 = actionMask flags (pairAction input rows i)
  prior : Previous s v input (recordAt rows i)
  wire : ∀ j, j < input.bytes.size → (publishMem s u.mem rows i n).read8 (wireAddr s input j) =
    input.bytes.data[j]!.toBitVec
  mem : v.mem = actionMemory s input (recordAt rows (i+1)) (publishMem s u.mem rows i n)
    (pairAction input rows i)

theorem ReadyPair.publish (ready : ReadyPair linked s u input rows i n flags (recordAt rows i))
    (state : ScanState linked s input rows u)
    (env : ScanHost layout ram linked start s input size placement) (here : Live layout ram start s m u)
    (wf : WellFormed rows input.bytes) (small : input.bytes.size ≤ 300)
    (time : peers.length = ticks (publication linked s input rows i n)) :
    ∃ final v, ScanPath layout ram linked start s m peers (publication linked s input rows i n) final v ∧
      ScanState linked s input rows v ∧ Published linked s u v input rows i n flags := by
  obtain ⟨l,rp,rfl,hl,hr⟩ := split_script peers
    [.parent (pairPlan linked s n (i+1) (recordAt rows (i+1)))]
    (fieldScript linked s input (recordAt rows i) (recordAt rows (i+1))) time
  rw [single_parent] at hl
  have fit := ready.prev.fit
  obtain ⟨t, put, reading, kept, write, exit⟩ := state.reading.write_pair ready.pc env.buffers
    env.enough here.perms ready.args ready.room ready.present (by omega)
  obtain ⟨mid, first⟩ := put.scan env.platform here hl
  obtain ⟨there, frame⟩ := state.pair env.buffers reading ready.room write
  have val (kind : (recordAt rows (i+1)).kind = .bytes) :
      (recordAt rows (i+1)).offset + (recordAt rows (i+1)).length ≤ input.bytes.size := by
    have fields := (wf.record _ ready.present).2.2
    rw [kind] at fields
    exact fields.2
  obtain ⟨final, v, last, result⟩ := env.apply_field first.live there.frozen there.reads
    reading exit there.wire fit val small hr
  have prev := frame.previous env.buffers ready.prev kept.indices.previous
  have fields := result.fields
  rw [kept 26#5 (by decide), ready.mask] at fields
  have effect := result.mem
  rw [write] at effect
  have bytes := there.wire.bytes
  rw [write] at bytes
  exact ⟨_, _, first.append last, there.output env.buffers result.reading result.outside result.reads,
    result.pc, result.indices.index.trans (kept.indices.index.trans ready.index),
    result.indices.pairs.trans (kept.indices.pairs.trans ready.args.count), fields,
    result.outside.previous env.buffers prev result.indices.previous, bytes, effect⟩

end Discv5.ENRDecode.RISCV64
