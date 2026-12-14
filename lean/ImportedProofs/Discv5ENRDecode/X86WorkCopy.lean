import ImportedProofs.Discv5ENRDecode.X86WorkBuffer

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

open Discv5.Baseline (Region)
open Discv5.Copy.X86_64 (Observation readBytes)
open Crypto.X86_64 (Event)
open EthLib.Networking.Enr (Enr)

variable {sig : Record} {src dst : Val} {events : List Observation} {record : Enr} {point : ByteArray}

open Discv5.Bucket.X86_64 (offset_in)
variable {j : Nat} {e : Edge} {m m' : Mem}

theorem WorkBuffer.keeps (w : WorkBuffer base a s off wire)
    (change : ChangesOnly m m' (workPtr s j) n) (fits : j + n ≤ 480)
    {ptr : Val} {k : Nat} (apart : ∀ i < k, ¬(workspace s).Contains (ptr + BitVec.ofNat 64 i)) :
    Unchanged m m' ptr k := by
  apply change.away
  intro i hi l hl eq
  apply apart i hi
  rw [eq, workPtr, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact offset_in w.valid (by change j + l < 480; omega)

theorem Copied.stable (c : Copied base layout a e t u src dst n events) : Stable a t u := by
  intro p fixed
  refine (c.memory p ?_).trans (c.call.keeps_unwritable p fixed)
  intro hit
  rw [← c.area] at hit
  exact fixed (c.entry.destinationGrant _ hit)

theorem Copied.work_frame
    (c : Copied base layout a e t u src (workPtr s j) n events)
    (r : ScanState s t a off wire rows) (ctx : ScanContext base layout a s extent off wire)
    (w : WorkBuffer base a s off wire) (fits : j + n ≤ 480) :
    ScanState s u a off wire rows ∧ Unchanged t.mem u.mem (outputBase s) 3208 := by
  have push := e.field_frame r.regs ctx.mapping ctx.input
  have unchanged : Unchanged (e.enter layout base t).mem u.mem (outputBase s) 3208 :=
    w.keeps c.changes fits fun _ hi => w.output _ (offset_in ctx.mapping.outputValid hi)
  have frame : FieldFrame s off wire (e.enter layout base t).mem u.mem :=
    ⟨⟨w.keeps c.changes fits w.locals, w.keeps c.changes fits w.saved, w.keeps c.changes fits w.items⟩,
      w.keeps c.changes fits w.wireBytes, unchanged.word (j := 72) (by decide)⟩
  have root := congrArg (fun z : Cpu => z.regs.r14) c.saved
  have ptr := congrArg (fun z : Cpu => z.regs.r13) c.saved
  exact ⟨(push.trans frame).scan r (c.after r.regs) root ptr,
    (e.output r.regs ctx.mapping.toClearRights).trans unchanged⟩

theorem Copied.row
    (c : Copied base layout a e t u (keyAddress s off value) dst value.length events)
    (r : ScanState s t a off wire rows) (ctx : ScanContext base layout a s extent off wire)
    (fit : value.offset + value.length ≤ wire.size) :
    readOctets u.mem dst value.length = (wireRowBytes wire value).data.toList := by
  have payload := r.bytes.push ctx.mapping ctx.input r.regs e
  rw [readOctets, c.bytes, keyAddress, payload.copy_bytes fit, row_bytes fit, List.map_map]
  exact List.map_id _

end Discv5.ENRDecode.X86_64
