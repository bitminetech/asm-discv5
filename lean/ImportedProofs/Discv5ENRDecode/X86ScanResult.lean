import ImportedProofs.Discv5ENRDecode.X86PublishedKey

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

open EthLib.Networking.Enr (Enr)

structure ScanResult (s t : Cpu) (off : Nat) (wire : ByteArray) (rows : Array Record)
    (initial : Mem) (record : Enr) (point : ByteArray) : Prop where
  required : RequiredRecord wire rows record point
  output : Emitted s off wire rows 3 0 initial t.mem record.pairs
  count : pairCount s t.mem = record.pairs.length
  key : publishedKey s t.mem = point.data.toList

theorem SequenceReady.result (r : SequenceReady s t a off wire rows)
    (ctx : ScanContext base layout a s extent off wire) (img : ScanImages base layout t)
    (pc : t.rip = base + 256#64) (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows)
    (shape : Portable.acceptedPrefix wire rows) {capacity : Nat} (enough : 10240 ≤ capacity) :
    ∃ u, ScanPath base layout a t u 1400000 (scanEvents base layout s off wire rows) ∧
      ScanState s u a off wire rows ∧
      ((reference capacity wire = .invalidRecord ∧ u.rip = base + 1158#64) ∨
       (u.rip = base + 929#64 ∧ ∃ record point,
         ScanResult s u off wire rows (scanMemory s t.mem t.regs.rax) record point)) := by
  have wf := (Discv5.RLPDecode.canonical_table parsed).1
  obtain ⟨u, result, run, state, walk, dest⟩ := r.scan ctx img pc wf parsed
  refine ⟨u, run, state, ?_⟩
  cases result with
  | false => exact .inl ⟨walk.reject parsed enough, dest⟩
  | true =>
    obtain ⟨record, point, req, out, count⟩ := walk.success parsed shape ctx.small
    have key := out.published ctx.mapping.toCountRights ctx.output wf
    exact .inr ⟨dest, record, point, req, out, count,
      key.trans (recordPublishedKey_matches record req.ordered req.publicKey req.length _)⟩

end Discv5.ENRDecode.X86_64
