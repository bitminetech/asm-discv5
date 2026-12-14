import ImportedProofs.Discv5ENRDecode.X86SignatureSetup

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

def workspace (s : Cpu) : Region := ⟨s.regs.get .rsi, 480⟩

structure WorkBuffer (base : Val) (a : Authority) (s : Cpu) (off : Nat) (wire : ByteArray) : Prop where
  valid : (workspace s).Valid
  writable : ∀ p, (workspace s).Contains p → a.writable p
  code : (copyCode base).Disjoint (workspace s)
  link : (clearLink s).Disjoint (workspace s)
  output : (clearOutput s).Disjoint (workspace s)
  wireBytes : ∀ i < wire.size, ¬(workspace s).Contains (dataBase s off + BitVec.ofNat 64 i)
  locals : ∀ i < 56, ¬(workspace s).Contains (localBase s + BitVec.ofNat 64 i)
  saved : ∀ i < 56, ¬(workspace s).Contains (savedBase s + BitVec.ofNat 64 i)
  items : ∀ i < 9624, ¬(workspace s).Contains (itemsPtr s + BitVec.ofNat 64 i)

variable {j : Nat} {p : Val}

def workPtr (s : Cpu) (j : Nat) := s.regs.get .rsi + BitVec.ofNat 64 j

theorem WorkBuffer.contains (w : WorkBuffer base a s off wire)
    (fits : j + n ≤ 480) (hit : (Region.mk (workPtr s j) n).Contains p) : (workspace s).Contains p := by
  obtain ⟨i, hi, rfl⟩ := region_index hit
  rw [workPtr, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact offset_in w.valid (by change j + i < 480; omega)

theorem WorkBuffer.slice (w : WorkBuffer base a s off wire)
    (r : ScanState s t a off wire rows) (ctx : ScanContext base layout a s extent off wire)
    (fit : value.offset + value.length ≤ wire.size) (room : j + value.length ≤ 480) :
    CopySlice base a s (keyAddress s off value) (workPtr s j) value.length := by
  refine ⟨r.bytes.readable ctx.valid fit, ?_, ?_, fun q code hit => w.code q code (w.contains room hit),
    fun q link hit => w.link q link (w.contains room hit), fun q hit => w.writable q (w.contains room hit)⟩
  · have bound : (s.regs.get .rsi).toNat + 480 ≤ 2^64 := w.valid
    change (workPtr s j).toNat + value.length ≤ 2^64
    rw [workPtr, BitVec.toNat_add, BitVec.toNat_ofNat]
    have less := (Nat.mod_le ((s.regs.get .rsi).toNat + j % 2^64) (2^64)).trans
      (Nat.add_le_add_left (Nat.mod_le _ _) _)
    omega
  · intro q input out
    obtain ⟨i, hi, rfl⟩ := region_index input
    have inside := w.contains room out
    rw [keyAddress, BitVec.add_assoc, ← BitVec.ofNat_add] at inside
    exact w.wireBytes _ (by omega) inside

theorem WorkBuffer.link_frame (w : WorkBuffer base a s off wire)
    (r : ParseRegisters s t) (h : ClearRights base layout a s) (e : Edge) :
    Unchanged t.mem (e.enter layout base t).mem (s.regs.get .rsi) 480 :=
  e.unchanged r h fun _ hi hit => w.link _ hit (offset_in w.valid hi)

end Discv5.ENRDecode.X86_64
