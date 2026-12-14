import ImportedProofs.Discv5ENRDecode.X86SuffixCopy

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
structure SuffixStep (base : Val) (layout : LinkLayout) (a : Authority) (s t u : Cpu)
    (off : Nat) (wire : ByteArray) (rows : Array Record) (events : List Observation) : Prop where
  setup : LinkedReplay (family base layout) a t (parentTrace Block.at1066.ops t) (suffixSetup t)
  call : SuffixCopy base layout a s (suffixSetup t) u off wire rows events
  front : parentTrace Block.at1066.ops t = blockEvents base .at1066 {rsp := localBase s}
  visible : seenCopy layout .content (suffixSetup t) events =
    copyEvents base (localBase s) (keyAddress s off (suffixRow wire rows))
      (workPtr s (suffixSlot wire rows)) layout .content (contentSize wire rows)

theorem ScanState.suffix (r : ScanState s t a off wire rows)
    (ctx : ScanContext base layout a s extent off wire) (img : ScanImages base layout t)
    (w : WorkBuffer base a s off wire) (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows)
    (shape : Portable.acceptedPrefix wire rows) (required : RequiredRecord wire rows record point)
    (head : HeaderRun base layout a s v t wire rows obs)
    (pos : t.regs.get .r15 = BitVec.ofNat 64 (contentStart rows))
    (size : localRead s t.mem 8 = BitVec.ofNat 64 (contentSize wire rows)) :
    ∃ u events, SuffixStep base layout a s t u off wire rows events ∧
      Stable a t u ∧ ScanState s u a off wire rows ∧ u.rip = base + 1084#64 ∧
      Unchanged t.mem u.mem (outputBase s) 3208 ∧ Unchanged t.mem u.mem (signaturePtr s) 64 ∧
      u.regs.rax = contentPtr s + BitVec.ofNat 64 (signedSize wire rows) ∧
      ∃ data, encode record.content = .ok data ∧
        readOctets u.mem (contentPtr s) (signedSize wire rows) = data.data.toList := by
  obtain ⟨setup, state, here, dst, src, len⟩ := r.suffix_setup ctx img head.pc head.endPtr pos size
  have same : Stable a t (suffixSetup t) := setup.keeps_unwritable
  have current := same.scan ctx img
  have fits := suffix_room (rows := rows) ctx.small
  have area := w.slice r ctx (content_extent parsed shape).le fits
  have small := content_small (rows := rows) ctx.small
  have count : ((suffixSetup t).regs.get .rdx).toNat = contentSize wire rows := by
    rw [len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨u, events, copy⟩ := IsCopy.content.invoke ctx.mapping.toClearRights ctx.copy state.regs
    here current.parent current.copy dst src count area
  obtain ⟨after, out⟩ := copy.work_frame state ctx w fits
  have rest := (suffix_preserves copy state ctx w).1
  refine ⟨u, events, ⟨setup, copy, trace1066 r.regs.live rfl head.pc r.regs.stack,
    copy.events state.regs here dst src count⟩, same.trans copy.stable, after, copy.pc, out, rest, ?_,
    signed_bytes copy state ctx w parsed shape required (fun _ h => head.bytes ctx.small h)⟩
  have final : u.regs.rax = (suffixSetup t).regs.get .rdi + (suffixSetup t).regs.get .rdx := copy.ptr
  rw [final, dst, len, ← suffix_pointer, BitVec.add_assoc, ← BitVec.ofNat_add]
  rfl

end Discv5.ENRDecode.X86_64
