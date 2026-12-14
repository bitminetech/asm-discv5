import ImportedProofs.Discv5ENRDecode.X86SuffixSetup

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
open Discv5.RLPHeader.X86_64 (Access Entry ImageLoaded continuation code output result returnSlot)
open Discv5.RLPHeader (ValidBase reference_bound ethlibReference ethlibReference_eq)
variable {obs : List Access}

open Discv5.RLPHeader.X86_64 (Completed Granted protectedState writeBytes)
open EthLib.Serialization.Rlp (lengthPrefix)
open EthLib.Serialization.Rlp (encode)

theorem readOctets_append (m : Mem) (p : Val) (j n : Nat) :
    readOctets m p (j + n) = readOctets m p j ++ readOctets m (p + BitVec.ofNat 64 j) n := by
  simp only [readOctets, copied_octets, AES128GHASH.RV64.octets]
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, BitVec.ofNat_add, BitVec.add_assoc]

theorem Unchanged.octets {m m' : Mem} (h : Unchanged m m' src n) :
    readOctets m' src n = readOctets m src n := congrArg (List.map UInt8.ofBitVec) h.bytes

abbrev SuffixCopy (base : Val) (layout : LinkLayout) (a : Authority) (s t u : Cpu)
    (off : Nat) (wire : ByteArray) (rows : Array Record) (events : List Observation) :=
  Copied base layout a .content t u (keyAddress s off (suffixRow wire rows))
    (workPtr s (suffixSlot wire rows)) (contentSize wire rows) events

theorem Copied.ptr {e : Edge} (c : Copied base layout a e t u src dst n events) :
    u.regs.rax = t.regs.rdi + t.regs.rdx :=
  (_root_.X86_64.discv5_copy.equal.reference _ _ _ _ c.entry c.run).2

theorem suffix_room (small : wire.size ≤ 300) : suffixSlot wire rows + contentSize wire rows ≤ 480 := by
  have bound := signed_bound (rows := rows) small
  unfold signedSize at bound
  unfold suffixSlot
  omega

theorem suffix_preserves (c : SuffixCopy base layout a s t u off wire rows events)
    (r : ScanState s t a off wire rows) (ctx : ScanContext base layout a s extent off wire)
    (w : WorkBuffer base a s off wire) :
    Unchanged t.mem u.mem (signaturePtr s) 64 ∧
    Unchanged t.mem u.mem (contentPtr s) (headerSize wire rows) := by
  have link := w.link_frame r.regs ctx.mapping.toClearRights .content
  have change : ChangesOnly (Edge.content.enter layout base t).mem u.mem
      (s.regs.get .rsi + BitVec.ofNat 64 (suffixSlot wire rows)) (contentSize wire rows) := c.changes
  have bound := suffix_room (rows := rows) ctx.small
  have size := header_size (rows := rows) ctx.small
  have start : suffixSlot wire rows = 72 + headerSize wire rows := rfl
  exact ⟨(link.subrange (by decide : 8 + 64 ≤ 480)).trans
      (change.subrange (by omega) (by decide : 8 + 64 ≤ 3208) (by omega)),
    (link.subrange (j := 72) (len := headerSize wire rows) (by omega)).trans
      (change.subrange (by omega) (by omega) (by omega))⟩

theorem signed_bytes (c : SuffixCopy base layout a s t u off wire rows events)
    (r : ScanState s t a off wire rows) (ctx : ScanContext base layout a s extent off wire)
    (w : WorkBuffer base a s off wire)
    (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows)
    (shape : Portable.acceptedPrefix wire rows) (required : RequiredRecord wire rows record point)
    (written : ∀ header, lengthPrefix .list (contentSize wire rows) = .ok header →
      readOctets t.mem (contentPtr s) (headerSize wire rows) = header.data.toList) :
    ∃ data, encode record.content = .ok data ∧
      readOctets u.mem (contentPtr s) (signedSize wire rows) = data.data.toList := by
  obtain ⟨header, prefixOk, encoded⟩ := required.signed parsed shape ctx.small
  have keep := (suffix_preserves c r ctx w).2
  have payload := Copied.row (value := suffixRow wire rows) c r ctx (content_extent parsed shape).le
  refine ⟨_, encoded, ?_⟩
  rw [signedSize, readOctets_append, keep.octets, written header prefixOk, suffix_pointer]
  change _ ++ readOctets u.mem _ (suffixRow wire rows).length = _
  rw [payload]
  simp

end Discv5.ENRDecode.X86_64
