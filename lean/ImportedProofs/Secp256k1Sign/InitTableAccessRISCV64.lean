import ImportedProofs.Secp256k1Sign.InitSequenceRISCV64
import Proofs.Discv5NodeFindRISCV64Loans

namespace Discv5.Init.RISCV64

open Crypto.RISCV64
open Discv5.Baseline (Address)
open Discv5.RecordBuild (stateAt)
open Discv5.RecordBuild.Change (Same window)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.EntrySet.RISCV64
open Discv5.Bucket.RISCV64 (Placement view)
open Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (VirtualState TranslatedMemory readView readView_bytes)
open Discv5.RISCV64.LinuxRAM (mappedBytes)

set_option maxRecDepth 40000
set_option maxHeartbeats 2900000

variable {s t : CPU} {f : Frame} {l : LinkLayout} {c : Config} {d : Fn} {e : Edge}
    {p : Placement} {layout : TranslatedMemory} {m n : RegisterMachine}

structure TableMap (layout : TranslatedMemory) (p : Placement) (f : Frame) : Prop where
  physical : p.physical = layout.backing
  stage : Visible layout f.stage 2096
  pool : Visible layout f.pool labels.length
  config : Visible layout f.config 152

theorem TableMap.bytes (map : TableMap layout p f) (v : VirtualState layout m s)
    {q : Address} (obs : layout.observed q) : (view p m).byteAt q = s.mem.read8 q := by
  change (m.mem[(p.physical q).toNat]?).getD 0 = _
  rw [map.physical]
  exact v.ram _ obs

theorem TableMap.word (map : TableMap layout p f) (v : VirtualState layout m s)
    {q : Address} (obs : Visible layout q 8) : mappedBytes (view p m) q 8 = s.mem.read64 q := by
  have same := NodeFind.RISCV64.mappedBytes_equal (view p m)
    (readView s.mem layout.observed layout.observed) q 8 (fun i hi => map.bytes v (obs i hi))
  rw [same,readView_bytes,readValue_eight]

theorem TableMap.agrees (map : TableMap layout p f) (v : VirtualState layout m s) :
    Same (window (view p m).byteAt f.stage) (stateAt s.mem f.stage) :=
  fun i hi => map.bytes v (map.stage i hi)

theorem TableMap.prior (map : TableMap layout p f) (v : VirtualState layout m (invoke l f e s)) :
    Same (window (view p m).byteAt f.stage) (stateAt s.mem f.stage) := by
  have keep := map.agrees v
  rw [invoke_memory] at keep
  exact keep

theorem TableMap.labels (map : TableMap layout p f) (v : VirtualState layout m (invoke l f e s))
    (pool : Pool s.mem.read8 f.pool) : Pool (view p m).byteAt f.pool := by
  intro i hi
  have read := map.bytes v (map.pool i hi)
  rw [invoke_memory] at read
  exact read.trans (pool i hi)

theorem incoming_value (v : VirtualState layout m (invoke l f e s)) :
    (valueLoan m).base = s.reg 13 ∧ (valueLoan m).size = (s.reg 14).toNat := by
  have a := v.regs.gprs 13
  have b := v.regs.gprs 14
  change (m.regs.get? .x13).map id = _ at a
  change (m.regs.get? .x14).map id = _ at b
  rw [Option.map_id,id_eq] at a b
  simp (config := {decide := true}) [valueLoan,a,b,invoke,entryState,CPU.put,CPU.reg]

end Discv5.Init.RISCV64
