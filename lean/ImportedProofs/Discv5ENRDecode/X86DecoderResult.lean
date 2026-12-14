import ImportedProofs.Discv5ENRDecode.X86ScanFinish

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Rlp.Reference (Record recordAt)
open Portable (wireRowBytes)
open EthLib.Networking.Enr (KEY_ID KEY_IP KEY_IP6 KEY_UDP KEY_UDP6)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000



variable {i n extent : Nat} {v : Cpu} {key value : Record}

open Rlp.Reference (WellFormed)

variable {prev : Option Record} {flags : Val}

open Discv5.Bucket.X86_64 (offset_in read_written_byte read_write_word)
open Discv5.Copy.X86_64 (readBytes)
open Portable (PairOutputRows pairRowWords SpanWords rowValueFields truncateWord)
open EthLib.Networking.Enr (Enr)
open EthLib.Serialization.Rlp (Item)

variable {m m' last : Mem} {j k width : Nat} {ptr : Val} {pairs : List (ByteArray × Item)}

variable {base : Val} {layout : LinkLayout} {a : Authority} {mask : Val}

variable {record : Enr} {point : ByteArray} {bytes : List UInt8}

open EthLib.Networking.Enr (keyLt)

variable {prior : EndpointBytes} {slot : EndpointSlot} {item : Item}

variable {events : List Discv5.Zero.X86_64.Observation}
  {len : 0 < wire.size ∧ wire.size ≤ 300} {trace : List Rlp.Baseline.Event}
  {sha keccak : Val} {sw kw : UInt32} {pointAuth verifyAuth : Authority}
  {z : Cpu} {capacity : Nat}

theorem DecoderContext.from_parse (d : DecoderContext base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire)
    (enough : 10240 ≤ scratchCapacity s)
    (run : Cleared base layout a s t events)
    (p : Parsed base layout a s t u extent off wire len trace) :
    ∃ out, DecoderPath base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire u out recordBudget ∧ Finished s out wire := by
  have h := d.scan.mapping
  cases parsed : Discv5.RLPDecode.reference .enr wire with
  | error failure =>
    obtain ⟨bad, _, out, steps, traceEq, returned, status, _⟩ := p.reject run h d.separate enough parsed
    exact ⟨out, .relax (.parent steps) (by unfold recordBudget; omega), .invalid returned status enough bad⟩
  | ok rows =>
    rcases p.prefix_result run h d.separate d.scan.table d.scan.input d.scan.load d.scan.valid parsed enough with
      ⟨bad, _, _, _, out, steps, traceEq, returned, status, _⟩ |
      ⟨shape, _, v, z, _, steps, prefixEq, callPC, call, pc, ready, _, _, regs, prepared⟩
    · exact ⟨out, .relax (.parent steps) (by unfold recordBudget; omega), .invalid returned status enough bad⟩
    · have empty := p.blank run d.scan d.disjoint regs prepared call
      have path := (ScanPath.parent steps).trans (.load .sequence call)
      have fixed := ((run.stable h.toClearRights).trans (p.stable d.write)).trans
        (show Stable a u z from path.keeps_unwritable)
      obtain ⟨out, tail, done⟩ := d.from_sequence enough parsed shape ready pc fixed empty
      exact ⟨out, .trans (.scan path) tail, done⟩

theorem DecoderEntry.execute (d : DecoderEntry base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire) :
    ∃ out, DecoderPath base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire s out instructionBudget ∧ Finished s out wire := by
  by_cases fits : 10240 ≤ scratchCapacity s
  · have h := d.count fits
    by_cases inside : 0 < wire.size ∧ wire.size ≤ 300
    · have c := d.context fits inside
      obtain ⟨t, _, clear⟩ := h.toClearRights.clear fits
      obtain ⟨u, _, p⟩ := c.scan.mapping.parse clear inside
      obtain ⟨out, tail, done⟩ := c.from_parse fits clear p
      exact ⟨out, .trans (.clear clear) (.trans (.parse p) tail), done⟩
    · obtain ⟨bad, t, _, _, out, clear, steps, traceEq, returned, status, _⟩ := h.reject_length fits (by omega)
      exact ⟨out, .relax (.trans (.clear clear) (.parent steps)) (by unfold instructionBudget; omega), .invalid returned status fits bad⟩
  · have short := Nat.lt_of_not_ge fits
    obtain ⟨_, out, path, smallEq, returned, status, frame⟩ := d.gate.small short
    have result : reference (scratchCapacity s) wire = .bufferTooSmall := by
      unfold reference referenceUsing
      rw [if_pos short]
    refine ⟨out, .relax (.parent path) (by unfold instructionBudget; omega), ⟨_, returned⟩, ?_, ?_, fun _ => frame⟩
    · rw [result]; exact status
    · rw [result]; intro _ h; contradiction

end Discv5.ENRDecode.X86_64
