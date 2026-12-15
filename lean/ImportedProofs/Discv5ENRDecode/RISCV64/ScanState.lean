import ImportedProofs.Discv5ENRDecode.RISCV64.ApplyAction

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

structure ScanState (linked : LinkedImage) (s : CPU) (input : ByteList) (rows : Array Record)
    (u : CPU) : Prop where
  reading : Reading linked s input rows u
  wire : Wire s u input
  frame : ExitFrame s u
  frozen : Frozen s u
  locals : LocalReads s u
  reads : Readable u.mem (outputBuffer s)
  permissions : KeepsReads s u

theorem ScanState.same (state : ScanState linked s input rows u)
    (reading : Reading linked s input rows v) (mem : v.mem = u.mem) :
    ScanState linked s input rows v :=
  ⟨reading, state.wire.keep mem, state.frame.keep
    (reading.cursor.stack.trans state.reading.cursor.stack.symm) mem,
    state.frozen.same mem, state.locals.same mem, by rw [mem]; exact state.reads,
    by intro a h; rw [mem]; exact state.permissions a h⟩

theorem ScanState.output (state : ScanState linked s input rows u)
    (b : Buffers s input size) (reading : Reading linked s input rows v)
    (frame : WritesOutput s u v) (reads : Readable v.mem (outputBuffer s)) :
    ScanState linked s input rows v :=
  ⟨reading, frame.wire b state.wire, frame.exit b state.frame reading.cursor.stack,
    state.frozen.output b frame,
    state.locals.outside b (fun a inside => frame a (fun hit => b.outputStack a ⟨hit, inside⟩)), reads, by
      intro a ha
      by_cases hit : (outputBuffer s).Contains a
      · exact reads.reads _ hit
      · rw [(cells_permit _ _ (frame a hit)).1]
        exact state.permissions a ha⟩

theorem ScanState.cache (state : ScanState linked s input rows u)
    (b : Buffers s input size) (reading : Reading linked s input rows v)
    (mem : v.mem = savedLength s u.mem key) :
    ScanState linked s input rows v :=
  ⟨reading, state.wire.local_store b 112 _ (by decide) mem, state.frame.store
    (reading.cursor.stack.trans state.reading.cursor.stack.symm) 112 _ (by decide) mem,
    state.frozen.local_store b 112 (by decide) _ mem, state.locals.store _ _ mem,
    by rw [mem]; exact state.reads.store64 _ _, state.permissions.store mem⟩

theorem Readable.store32 {mem : Memory} {r : Crypto.Baseline.Region}
    (rd : Readable mem r) (addr : Addr) (x : BitVec 32) : Readable (mem.write32 addr x) r :=
  ⟨rd.valid, fun a h => Crypto.ARM64.Imported.canRead_write32 _ _ _ _ _ (rd.reads a h)⟩

theorem Readable.pair {mem : Memory} {r : Crypto.Baseline.Region}
    (rd : Readable mem r) (addr : Addr) (key value : Record) : Readable (putPair mem addr key value) r := by
  unfold putPair putValue putKind putKey
  repeat apply Readable.store32
  exact rd

theorem ScanState.pair (state : ScanState linked s input rows u)
    (b : Buffers s input size) (reading : Reading linked s input rows v) (small : n < 128)
    (mem : v.mem = putPair u.mem (pairBase s n) key value) :
    ScanState linked s input rows v ∧ WritesOutput s u v := by
  have frame : SlotFrame s n u.mem v.mem := by
    rw [mem]
    exact b.pair_frame small _ _ _
  have out := frame.output (u := u) (v := v) b small
  exact ⟨state.output b reading out (by rw [mem]; exact state.reads.pair _ _ _), out⟩

theorem WritesOutput.previous (frame : WritesOutput s u v) (b : Buffers s input size)
    (before : Previous s u input key) (eq : v.reg 24#5 = u.reg 24#5) : Previous s v input key := by
  refine ⟨eq.trans before.ptr, before.live, ?_, before.fit⟩
  apply Eq.trans _ before.width
  apply Crypto.ARM64.Imported.entry_read64_cells
  intro j hj
  apply frame
  intro hit
  apply b.outputStack _ ⟨hit, b.local_inside (d := 112) (by decide) _ ?_⟩
  rw [show 112#64 = BitVec.ofNat 64 112 from rfl, ← local_base]
  exact Crypto.ARM64.Imported.caller_region_contains_offset _ (b.local_valid (by decide)) j hj

structure LoopAt (linked : LinkedImage) (s u : CPU) (input : ByteList) (rows : Array Record)
    (i n : Nat) (flags : Addr) (prev : Option Record) : Prop where
  pc : u.pc = linkedAddress linked + 234#64
  index : u.reg 23#5 = BitVec.ofNat 64 i
  count : u.reg 25#5 = BitVec.ofNat 64 n
  mask : u.reg 26#5 = flags
  previous : priorKey s u input prev
  bound : i ≤ rows.size
  room : n ≤ 128

theorem priorKey.keep (h : priorKey s u input prev) (k : ScanKept u v) : priorKey s v input prev := by
  cases prev with
  | none => exact k.previous.trans h
  | some row => exact Previous.keep h k

end Discv5.ENRDecode.RISCV64
