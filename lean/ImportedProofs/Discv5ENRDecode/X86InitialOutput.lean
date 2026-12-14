import ImportedProofs.Discv5ENRDecode.X86Publication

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

theorem Blank.held (empty : Blank s m) (same : Unchanged m m' (outputBase s) 3208) : Blank s m' := by
  intro i hi other
  exact (same i hi).trans (empty i hi other)

theorem Blank.localStore (empty : Blank s m)
    (h : CountRights base layout a s wire) (o : OutputRights s a off wire)
    (fit : j + 8 ≤ 56) (x : Val) : Blank s (localWrite s m j x) :=
  empty.held (local_output o h.outputValid fit)

theorem Blank.scan (empty : Blank s m)
    (h : CountRights base layout a s wire) (o : OutputRights s a off wire)
    (x : Val) : Blank s (scanMemory s m x) := by
  have seq : Blank s (outputWrite s m 72 x) := by
    intro i hi skip
    have keep := word_range s m 72 x (by decide) (k := i) (width := 1) (by omega) (by omega)
    have eq := keep 0 (by decide)
    rw [BitVec.add_zero] at eq
    exact eq.trans (empty _ hi skip)
  exact ((seq.localStore h o (j := 8) (by decide) 0).localStore h o (j := 16) (by decide) 0).localStore
    h o (j := 24) (by decide) 0

theorem Parsed.blank (p : Parsed base layout a s t u extent off wire len trace)
    (run : Cleared base layout a s t events) (ctx : ScanContext base layout a s extent off wire)
    (separate : ∀ i < 3208, OutsideParse base layout s (outputBase s + BitVec.ofNat 64 i))
    (regs : ParseRegisters s v) (ready : PrefixReady s u v off rows)
    {access : List Discv5.LoadBE.X86_64.Access}
    (load : Loaded base layout a .sequence v z (recordAt rows 2).length access) :
    Blank s (scanMemory s z.mem z.regs.rax) := by
  have h := ctx.mapping
  have empty : Blank s u.mem := by
    intro i hi _
    rw [p.keeps run h _ (separate i hi), run.memory, Discv5.Zero.reference]
    exact if_pos (offset_in h.outputValid hi)
  have start : Blank s v.mem := by
    rw [ready.memory]
    exact (empty.localStore h.toCountRights ctx.output (j := 0) (by decide) _).localStore
      h.toCountRights ctx.output (j := 40) (by decide) _
  have keep : Unchanged v.mem z.mem (outputBase s) 3208 := by
    apply load.unchanged regs h.toClearRights
    intro i inside hit
    exact h.apartLink _ hit (offset_in h.outputValid inside)
  exact (start.held keep).scan h.toCountRights ctx.output _

end Discv5.ENRDecode.X86_64
